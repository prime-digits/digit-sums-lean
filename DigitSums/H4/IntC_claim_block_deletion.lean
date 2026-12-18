import Mathlib
import DigitSums.H4.IntSkeleton
import DigitSums.H4.CauchyTranslate
import DigitSums.H4.PolyCube
import DigitSums.H4.IntervalFourier
import DigitSums.ErdosTuran

/-!
# Q8010: `claim_block_deletion` (INT §8 ¶1–3)

Structure (no `sorry`; every piece below is proved).
* Affine reduction (INT §7 ¶1): `claim_block_deletion_flow`, `claim_block_deletion_tmean`
  (`tmean = tAff`, the `y`-mean of the affine phases `⌊P(z_ω)/Q⌋ + P'(z_ω) y mod Q`).
* Draw laws of INT §8 ¶1: `claim_block_deletion_steps` (one `y`-step per deleted block
  `(corner, endpoint)`, plus `D + 2` unrestricted steps), `claim_block_deletion_Tstep`/`_T`/`_π`
  (uniform on `[0,J)`, on multiples of `V0`, or on `‖a_ω t/b^v‖ ≤ L^{-1-ρ}/10`).
* (vdC) `claim_block_deletion_vdc`: iterated Cauchy–translate (from `cauchy_translate`).
* (b) `claim_block_deletion_poly`: the polynomial phase dies in `> D` steps.
* (a) `claim_block_deletion_delete` ← `claim_block_deletion_guard` ← `claim_block_deletion_guard_arc`
  (Erdős–Turán + first test of (9) at the preceding endpoint) and the algebra
  (`claim_block_deletion_F0_eq`, `claim_block_deletion_cube_cancel`, `claim_block_deletion_blk_inv`).
* (c) `claim_block_deletion_uniform` ← `claim_block_deletion_uniform_ct` ← `claim_block_deletion_ap_grid`
  ← `claim_block_deletion_badcells` (+ Erdős–Turán), with `claim_block_deletion_g_eq`.
* (d) `claim_block_deletion_d` ← `claim_block_deletion_carry` (carry arrays) and
  `claim_block_deletion_density` ← `claim_block_deletion_E_prod` (independent steps) and
  `claim_block_deletion_step_density` ← `claim_block_deletion_step_free` (unrestricted steps),
  `claim_block_deletion_step_bottom_ct` (bottom steps) and
  `claim_block_deletion_step_drawn` (restricted steps: 2D Fejér majorant `claim_block_deletion_fejer2`).
* bookkeeping: `claim_block_deletion_JY`, `_Kbound`, `_Bmem`, `_LY`, `_scales`, `_prev_B`, `_prev_struct`.
* `claim_block_deletion_core` (claim for `tAff`) and `claim_block_deletion_proof` (the claim).
-/

open Finset Polynomial

namespace H4.Int

/-- digit sum splits at `b^k`. -/
theorem claim_block_deletion_digits_split (b : ℕ) (hb : 2 ≤ b) (k m : ℕ) :
    (Nat.digits b m).sum = (Nat.digits b (m % b ^ k)).sum + (Nat.digits b (m / b ^ k)).sum := by
  have step : ∀ n : ℕ, (Nat.digits b n).sum = n % b + (Nat.digits b (n / b)).sum := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Nat.digits_def' (by omega) hn, List.sum_cons]
  have single : ∀ n : ℕ, n < b → (Nat.digits b n).sum = n := by
    intro n hn
    rw [step n, Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn]; simp
  induction k generalizing m with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    have hbk : 0 < b ^ k := pow_pos (by omega) k
    rw [ih m]
    have h1 := ih (m % b ^ (k + 1))
    have e1 : m % b ^ (k + 1) % b ^ k = m % b ^ k :=
      Nat.mod_mod_of_dvd m (pow_dvd_pow b (Nat.le_succ k))
    have e2 : m % b ^ (k + 1) / b ^ k = m / b ^ k % b := by
      rw [pow_succ]; exact Nat.mod_mul_right_div_self m (b ^ k) b
    rw [e1, e2, single _ (Nat.mod_lt _ (by omega))] at h1
    rw [h1, step (m / b ^ k), Nat.div_div_eq_div_mul, ← pow_succ]
    ring

/-- the affine form of the low part at `z + Qy` (INT §7 ¶1). -/
theorem claim_block_deletion_flow (ct : Ctx) (hb : 2 ≤ ct.b) (γ : ℝ) (Rp : ℝ[X]) (z : ℤ) (y : ℕ) :
    ct.Flow γ Rp (z + (ct.Q : ℤ) * y) =
      Spec.e (γ * (Spec.sb ct.b (ct.P.eval z % (ct.Q : ℤ)) : ℝ)) *
        Spec.e (γ * (Spec.sb ct.b ((ct.P.eval z / (ct.Q : ℤ) + (derivative ct.P).eval z * y)
          % (ct.Q : ℤ)) : ℝ) + Rp.eval (((z + (ct.Q : ℤ) * y : ℤ)) : ℝ)) := by
  set Qz : ℤ := (ct.Q : ℤ) with hQz
  have hQn : 0 < ct.Q := pow_pos (by omega) _
  have hQ : 0 < Qz := by rw [hQz]; exact_mod_cast hQn
  obtain ⟨k, hk⟩ := binomExpansion ct.P z (Qz * y)
  set r0 := ct.P.eval z % Qz with hr0
  set q0 := ct.P.eval z / Qz with hq0
  set a := (derivative ct.P).eval z with ha
  have hP : ct.P.eval z = r0 + Qz * q0 := by
    have := Int.mul_ediv_add_emod (ct.P.eval z) Qz
    linarith
  have hr0nn : 0 ≤ r0 := Int.emod_nonneg _ hQ.ne'
  have hr0lt : r0 < Qz := Int.emod_lt_of_pos _ hQ
  obtain ⟨w', hw'⟩ : ∃ w', w' = (q0 + a * y) % Qz := ⟨_, rfl⟩
  have hw'nn : 0 ≤ w' := by rw [hw']; exact Int.emod_nonneg _ hQ.ne'
  have hw'lt : w' < Qz := by rw [hw']; exact Int.emod_lt_of_pos _ hQ
  -- P(z + Qy) mod Q² = r0 + Q w'
  have hmod : ct.P.eval (z + Qz * y) % (ct.b : ℤ) ^ (2 * ct.A) = r0 + Qz * w' := by
    have hb2 : (ct.b : ℤ) ^ (2 * ct.A) = Qz * Qz := by
      rw [hQz]; unfold Ctx.Q; push_cast; ring
    rw [hb2]
    have hdecomp : ct.P.eval (z + Qz * y) =
        (r0 + Qz * w') + Qz * Qz * ((q0 + a * y) / Qz + k * y ^ 2) := by
      rw [hk, hP]
      have := Int.mul_ediv_add_emod (q0 + a * y) Qz
      linear_combination (-Qz) * this - Qz * hw'
    rw [hdecomp, Int.add_mul_emod_self_left]
    apply Int.emod_eq_of_lt
    · positivity
    · nlinarith
  have hsb : Spec.sb ct.b (r0 + Qz * w') = Spec.sb ct.b r0 + Spec.sb ct.b w' := by
    unfold Spec.sb
    have hcast : (r0 + Qz * w').toNat = r0.toNat + ct.b ^ ct.A * w'.toNat := by
      have h1 : ((r0 + Qz * w').toNat : ℤ) = ((r0.toNat + ct.b ^ ct.A * w'.toNat : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (by positivity)]
        push_cast
        rw [Int.toNat_of_nonneg hr0nn, Int.toNat_of_nonneg hw'nn, hQz]
        unfold Ctx.Q; push_cast; ring
      exact_mod_cast h1
    have hr0n : r0.toNat < ct.b ^ ct.A := by
      have : r0.toNat < ct.Q := by omega
      simpa [Ctx.Q] using this
    rw [hcast, claim_block_deletion_digits_split ct.b hb ct.A]
    congr 2
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0n]
    · rw [Nat.add_mul_div_left _ _ (pow_pos (by omega) _), Nat.div_eq_of_lt hr0n, zero_add]
  unfold Ctx.Flow
  rw [hmod, hsb, ← hw', ← H4.e_add]
  · congr 1
    push_cast
    ring

/-- the absolute `y`-mean of the product over terminal corners of the affine phases
`e(γ s_b((⌊P(z_ω)/Q⌋ + P'(z_ω) y) mod Q) + R(z_ω + Qy))` (INT §7 ¶1: the digits in `[A, 2A)`). -/
noncomputable def claim_block_deletion_tAff (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (γ : ℝ) (Rp : ℝ[X]) (x : ℤ)
    (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) : ℝ :=
  ‖((ct.Y : ℂ))⁻¹ * ∑ y ∈ Finset.range ct.Y, ∏ ω : Fin N → Bool,
      cpow ω (Spec.e (γ * (Spec.sb ct.b ((ct.P.eval (ct.zc s x M u t t' ω) / (ct.Q : ℤ)
        + (derivative ct.P).eval (ct.zc s x M u t t' ω) * y) % (ct.Q : ℤ)) : ℝ)
        + Rp.eval (((ct.zc s x M u t t' ω + (ct.Q : ℤ) * y : ℤ)) : ℝ)))‖

/-- `tmean = tAff`: the constant low digits (below `A`) drop out of the absolute value. -/
theorem claim_block_deletion_tmean (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (s : Sched ct.H N) (γ : ℝ)
    (Rp : ℝ[X]) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) :
    ct.tmean s γ Rp x M u t t' = claim_block_deletion_tAff ct s γ Rp x M u t t' := by
  unfold Ctx.tmean claim_block_deletion_tAff
  simp_rw [claim_block_deletion_flow ct hb, GCSAux.cpow_mul, Finset.prod_mul_distrib,
    ← Finset.mul_sum]
  rw [mul_left_comm, norm_mul (∏ ω : Fin N → Bool, _), norm_prod]
  rw [Finset.prod_eq_one (fun ω _ => by rw [GCSAux.norm_cpow, H4.norm_e]), one_mul]

/-! ## Generic cube machinery (recursive differencing, draw laws, iterated Cauchy) -/

/-- one differencing step `g ↦ g(· + s) · conj g`. -/
noncomputable def claim_block_deletion_dstep {A : Type*} [Add A] (s : A) (g : A → ℂ) : A → ℂ :=
  fun u => g (u + s) * (starRingEnd ℂ) (g u)

/-- the iterated differencing (alternating cube) in the directions `h 0, …, h (K-1)`. -/
noncomputable def claim_block_deletion_cube {A : Type*} [Add A] :
    (K : ℕ) → (Fin K → A) → (A → ℂ) → A → ℂ
  | 0, _, g => g
  | K + 1, h, g => claim_block_deletion_cube K (Fin.tail h) (claim_block_deletion_dstep (h 0) g)

/-- expectation over two independent draw vectors `t, t'` (law `π i` on `T i` in coordinate `i`)
of a function of the direction vector `t - t'`. -/
noncomputable def claim_block_deletion_E {K : ℕ} (T : Fin K → Finset ℤ) (π : Fin K → ℤ → ℝ)
    (Φ : (Fin K → ℤ) → ℝ) : ℝ :=
  ∑ t ∈ Fintype.piFinset T, ∑ t' ∈ Fintype.piFinset T, (∏ i, (π i (t i) * π i (t' i))) * Φ (t - t')

theorem claim_block_deletion_wsum {K : ℕ} (T : Fin K → Finset ℤ) (π : Fin K → ℤ → ℝ)
    (h1 : ∀ i, ∑ t ∈ T i, π i t = 1) :
    ∑ t ∈ Fintype.piFinset T, ∑ t' ∈ Fintype.piFinset T, ∏ i, (π i (t i) * π i (t' i)) = 1 := by
  simp_rw [Finset.prod_mul_distrib]
  rw [← Finset.sum_mul_sum, ← Finset.prod_univ_sum]
  simp [h1]

theorem claim_block_deletion_E_const {K : ℕ} (T : Fin K → Finset ℤ) (π : Fin K → ℤ → ℝ)
    (h1 : ∀ i, ∑ t ∈ T i, π i t = 1) (Φ : (Fin K → ℤ) → ℝ) (c : ℝ) :
    claim_block_deletion_E T π (fun h => Φ h + c) = claim_block_deletion_E T π Φ + c := by
  unfold claim_block_deletion_E
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [claim_block_deletion_wsum T π h1, one_mul]

theorem claim_block_deletion_E_mono {K : ℕ} (T : Fin K → Finset ℤ) (π : Fin K → ℤ → ℝ)
    (h0 : ∀ i t, 0 ≤ π i t) (Φ1 Φ2 : (Fin K → ℤ) → ℝ)
    (h : ∀ t ∈ Fintype.piFinset T, ∀ t' ∈ Fintype.piFinset T, Φ1 (t - t') ≤ Φ2 (t - t')) :
    claim_block_deletion_E T π Φ1 ≤ claim_block_deletion_E T π Φ2 := by
  unfold claim_block_deletion_E
  refine Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun t' ht' => ?_
  exact mul_le_mul_of_nonneg_left (h t ht t' ht')
    (Finset.prod_nonneg fun i _ => mul_nonneg (h0 _ _) (h0 _ _))

theorem claim_block_deletion_sum_pi_succ {K : ℕ} (T : Fin (K + 1) → Finset ℤ)
    (f : (Fin (K + 1) → ℤ) → ℝ) :
    ∑ t ∈ Fintype.piFinset T, f t =
      ∑ a ∈ T 0, ∑ r ∈ Fintype.piFinset (Fin.tail T), f (Fin.cons a r) := by
  have h := Finset.filter_piFinset_eq_map_consEquiv T (fun _ => True)
  rw [Finset.filter_true_of_mem (fun _ _ => trivial)] at h
  rw [h, Finset.sum_map, Finset.sum_product, Finset.filter_true_of_mem (fun _ _ => trivial)]
  rfl

theorem claim_block_deletion_E_succ {K : ℕ} (T : Fin (K + 1) → Finset ℤ) (π : Fin (K + 1) → ℤ → ℝ)
    (Φ : (Fin (K + 1) → ℤ) → ℝ) :
    claim_block_deletion_E T π Φ = ∑ a ∈ T 0, ∑ a' ∈ T 0, π 0 a * π 0 a' *
      claim_block_deletion_E (Fin.tail T) (fun i => π i.succ) (fun h' => Φ (Fin.cons (a - a') h')) := by
  unfold claim_block_deletion_E
  rw [claim_block_deletion_sum_pi_succ]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [claim_block_deletion_sum_pi_succ T (fun t' => _ * _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r' _ => ?_
  have hc : (Fin.cons a r : Fin (K + 1) → ℤ) - Fin.cons a' r' = Fin.cons (a - a') (r - r') := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [hc, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

theorem claim_block_deletion_pow_le (X A e : ℝ) (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hA0 : 0 ≤ A)
    (hA1 : A ≤ 1) (he : 0 ≤ e) (h : X ≤ A + e) (M : ℕ) : X ^ M ≤ A ^ M + M * e := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hAM : A ^ M ≤ 1 := pow_le_one₀ hA0 hA1
    have hAM0 : 0 ≤ A ^ M := pow_nonneg hA0 M
    have hXM0 : 0 ≤ X ^ M := pow_nonneg hX0 M
    calc X ^ (M + 1) = X ^ M * X := pow_succ _ _
      _ ≤ (A ^ M + M * e) * X := mul_le_mul_of_nonneg_right ih hX0
      _ = A ^ M * X + (M * e) * X := by ring
      _ ≤ A ^ M * X + M * e := by
          have := mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ M * e) hX1
          linarith
      _ ≤ A ^ M * (A + e) + M * e := by
          have := mul_le_mul_of_nonneg_left h hAM0
          linarith
      _ ≤ A ^ (M + 1) + ((M + 1 : ℕ) : ℝ) * e := by
          have := mul_le_of_le_one_left he hAM
          rw [pow_succ]; push_cast; nlinarith

theorem claim_block_deletion_norm_dstep (g : ℤ → ℂ) (hg : ∀ u, ‖g u‖ ≤ 1) (c : ℤ) (u : ℤ) :
    ‖claim_block_deletion_dstep c g u‖ ≤ 1 := by
  unfold claim_block_deletion_dstep
  rw [norm_mul, Complex.norm_conj]
  calc ‖g (u + c)‖ * ‖g u‖ ≤ 1 * 1 :=
        mul_le_mul (hg _) (hg _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- (generic, PROVED) iterated Cauchy–translate (INT §8 ¶3, "Repeating the Cauchy step of
Section 6 costs `O(J/Y)` per step"): `K` differencing steps with draw laws `π i` on `T i ⊆ [-S, S]`. -/
theorem claim_block_deletion_vdc (Y : ℕ) (hY : 1 ≤ Y) (S : ℕ) : ∀ (K : ℕ) (T : Fin K → Finset ℤ)
    (π : Fin K → ℤ → ℝ), (∀ i t, 0 ≤ π i t) → (∀ i, ∑ t ∈ T i, π i t = 1) →
    (∀ i, ∀ t ∈ T i, |t| ≤ S) → ∀ g : ℤ → ℂ, (∀ u, ‖g u‖ ≤ 1) →
    ‖avg Y g‖ ^ (2 ^ K) ≤ claim_block_deletion_E T π
        (fun h => ‖avg Y (claim_block_deletion_cube K h g)‖)
      + 2 ^ K * (6 * (S : ℝ) / Y + 4 * ((S : ℝ) / Y) ^ 2) := by
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  set e : ℝ := 6 * (S : ℝ) / Y + 4 * ((S : ℝ) / Y) ^ 2 with he
  have he0 : 0 ≤ e := by positivity
  intro K
  induction K with
  | zero =>
    intro T π h0 h1 hT g hg
    have : (fun h : Fin 0 → ℤ => ‖avg Y (claim_block_deletion_cube 0 h g)‖)
        = fun h => 0 + ‖avg Y g‖ := by funext h; simp [claim_block_deletion_cube]
    rw [this, claim_block_deletion_E_const T π h1]
    have hE0 : claim_block_deletion_E T π (fun _ => (0 : ℝ)) = 0 := by
      simp [claim_block_deletion_E]
    rw [hE0]
    simp only [pow_zero, pow_one, zero_add, one_mul]
    linarith
  | succ K ih =>
    intro T π h0 h1 hT g hg
    have hct := cauchy_translate Y hY (T 0) (π 0) (h0 0) (h1 0) S (hT 0) g hg
    set w : ℤ → ℤ → ℝ := fun a a' => π 0 a * π 0 a' with hw
    set z : ℤ → ℤ → ℝ := fun a a' => ‖avg Y (claim_block_deletion_dstep (a - a') g)‖ with hz
    have hz1 : ∀ a a', z a a' ≤ 1 := fun a a' =>
      norm_avg_le Y hY _ 1 (claim_block_deletion_norm_dstep g hg (a - a'))
    have hw0 : ∀ a a', 0 ≤ w a a' := fun a a' => mul_nonneg (h0 0 a) (h0 0 a')
    have hwsum : ∑ a ∈ T 0, ∑ a' ∈ T 0, w a a' = 1 := by
      simp only [hw, ← Finset.sum_mul_sum, h1 0, one_mul]
    set A : ℝ := ∑ a ∈ T 0, ∑ a' ∈ T 0, w a a' * z a a' with hA
    have hsn : ‖∑ t ∈ T 0, ∑ t' ∈ T 0, ((π 0 t * π 0 t' : ℝ) : ℂ) *
        avg Y (fun u => g (u + t - t') * (starRingEnd ℂ) (g u))‖ ≤ A := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun a' _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 a a')]
      refine le_of_eq ?_
      have : (fun u => g (u + a - a') * (starRingEnd ℂ) (g u)) =
          claim_block_deletion_dstep (a - a') g := by
        funext u; simp [claim_block_deletion_dstep, add_sub_assoc]
      rw [this]
    have hstep : ‖avg Y g‖ ^ 2 ≤ A + e := by
      rw [he]; linarith [hct, hsn]
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun a' _ =>
      mul_nonneg (hw0 a a') (norm_nonneg _)
    have hA1 : A ≤ 1 := by
      calc A ≤ ∑ a ∈ T 0, ∑ a' ∈ T 0, w a a' * 1 :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun a' _ =>
              mul_le_mul_of_nonneg_left (hz1 a a') (hw0 a a')
        _ = 1 := by simp only [mul_one, hwsum]
    have hX1 : ‖avg Y g‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_avg_le Y hY g 1 hg)
    have hpow := claim_block_deletion_pow_le _ A e (by positivity) hX1 hA0 hA1 he0 hstep (2 ^ K)
    -- Jensen
    have hjen : A ^ (2 ^ K) ≤ ∑ a ∈ T 0, ∑ a' ∈ T 0, w a a' * z a a' ^ (2 ^ K) := by
      have := Real.pow_arith_mean_le_arith_mean_pow (T 0 ×ˢ T 0) (fun p => w p.1 p.2)
        (fun p => z p.1 p.2) (fun p _ => hw0 _ _) (by rw [Finset.sum_product]; exact hwsum)
        (fun p _ => norm_nonneg _) (2 ^ K)
      simpa only [Finset.sum_product, hA] using this
    -- induction hypothesis on each differenced function
    have hih : ∀ a a', z a a' ^ (2 ^ K) ≤ claim_block_deletion_E (Fin.tail T) (fun i => π i.succ)
        (fun h' => ‖avg Y (claim_block_deletion_cube K h' (claim_block_deletion_dstep (a - a') g))‖)
        + 2 ^ K * e := fun a a' =>
      ih (Fin.tail T) (fun i => π i.succ) (fun i t => h0 _ _) (fun i => h1 _)
        (fun i => hT _) _ (claim_block_deletion_norm_dstep g hg (a - a'))
    have hE := claim_block_deletion_E_succ T π
      (fun h => ‖avg Y (claim_block_deletion_cube (K + 1) h g)‖)
    have hE' : claim_block_deletion_E T π (fun h => ‖avg Y (claim_block_deletion_cube (K + 1) h g)‖)
        = ∑ a ∈ T 0, ∑ a' ∈ T 0, w a a' * claim_block_deletion_E (Fin.tail T) (fun i => π i.succ)
          (fun h' => ‖avg Y (claim_block_deletion_cube K h' (claim_block_deletion_dstep (a - a') g))‖) := by
      rw [hE]; rfl
    have hsum : ∑ a ∈ T 0, ∑ a' ∈ T 0, w a a' * z a a' ^ (2 ^ K) ≤
        claim_block_deletion_E T π (fun h => ‖avg Y (claim_block_deletion_cube (K + 1) h g)‖)
          + 2 ^ K * e := by
      rw [hE']
      calc _ ≤ ∑ a ∈ T 0, ∑ a' ∈ T 0, w a a' * (claim_block_deletion_E (Fin.tail T)
              (fun i => π i.succ) (fun h' => ‖avg Y (claim_block_deletion_cube K h'
                (claim_block_deletion_dstep (a - a') g))‖) + 2 ^ K * e) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun a' _ =>
              mul_le_mul_of_nonneg_left (hih a a') (hw0 a a')
        _ = _ := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hwsum, one_mul]
    rw [pow_succ', pow_mul]
    push_cast at hpow ⊢
    have h2 : (2:ℝ) ^ (K + 1) * e = 2 ^ K * e + 2 ^ K * e := by ring
    linarith [hpow, hjen, hsum, h2]

/-- (generic, PROVED) INT §8 ¶1 "Append unrestricted steps, at least two and more than the degree
of R": a polynomial phase of degree `< K` disappears from a `K`-step cube. -/
theorem claim_block_deletion_poly : ∀ (K : ℕ) (h : Fin K → ℤ) (Sp : ℝ[X]), Sp.degree < K →
    ∀ g : ℤ → ℂ, claim_block_deletion_cube K h (fun y => Spec.e (Sp.eval (y : ℝ)) * g y)
      = claim_block_deletion_cube K h g := by
  intro K
  induction K with
  | zero =>
    intro h Sp hS g
    have : Sp = 0 := Polynomial.degree_eq_bot.mp (by simpa using hS)
    subst this
    funext y
    simp [claim_block_deletion_cube, Spec.e]
  | succ K ih =>
    intro h Sp hS g
    set c : ℤ := h 0
    set Sp' : ℝ[X] := -(Sp - Sp.comp (Polynomial.X + Polynomial.C (c : ℝ))) with hSp'
    have hdeg : Sp'.degree < K := by
      rw [hSp', Polynomial.degree_neg]; exact degree_sub_comp_lt K Sp (by exact_mod_cast hS) _
    have hd : claim_block_deletion_dstep c (fun y => Spec.e (Sp.eval (y : ℝ)) * g y)
        = fun y : ℤ => Spec.e (Sp'.eval (y : ℝ)) * claim_block_deletion_dstep c g y := by
      funext y
      unfold claim_block_deletion_dstep
      rw [map_mul, conj_e]
      have : Sp'.eval (y : ℝ) = Sp.eval (((y + c : ℤ)) : ℝ) + -Sp.eval (y : ℝ) := by
        rw [hSp']; simp; ring
      rw [this, H4.e_add]
      ring
    show claim_block_deletion_cube K (Fin.tail h) (claim_block_deletion_dstep (h 0) _) =
      claim_block_deletion_cube K (Fin.tail h) (claim_block_deletion_dstep (h 0) g)
    rw [hd, ih _ Sp' hdeg]

/-! ## Closed form of the cube and the pairing cancellation (PROVED) -/

/-- conjugation pattern of the recursive cube: conjugate iff the number of `false` entries is odd. -/
noncomputable def claim_block_deletion_cq {K : ℕ} (S : Fin K → Bool) (z : ℂ) : ℂ :=
  if Even (Finset.univ.filter (fun i => S i = false)).card then z else (starRingEnd ℂ) z

theorem claim_block_deletion_cq_mul {K : ℕ} (S : Fin K → Bool) (a c : ℂ) :
    claim_block_deletion_cq S (a * c) = claim_block_deletion_cq S a * claim_block_deletion_cq S c := by
  unfold claim_block_deletion_cq; split_ifs <;> simp [map_mul]

theorem claim_block_deletion_cq_prod {K : ℕ} (S : Fin K → Bool) {ι : Type*} (P : Finset ι)
    (f : ι → ℂ) : claim_block_deletion_cq S (∏ p ∈ P, f p) = ∏ p ∈ P, claim_block_deletion_cq S (f p) := by
  unfold claim_block_deletion_cq; split_ifs <;> simp [map_prod]

theorem claim_block_deletion_cq_norm {K : ℕ} (S : Fin K → Bool) (z : ℂ) :
    ‖claim_block_deletion_cq S z‖ = ‖z‖ := by
  unfold claim_block_deletion_cq; split_ifs <;> simp

theorem claim_block_deletion_card_cons_false {K : ℕ} (c : Bool) (S : Fin K → Bool) :
    (Finset.univ.filter (fun i : Fin (K + 1) => (Fin.cons c S : Fin (K + 1) → Bool) i = false)).card
      = (if c then 0 else 1) + (Finset.univ.filter (fun i => S i = false)).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  cases c <;> simp

theorem claim_block_deletion_prod_cons {K : ℕ} (F : (Fin (K + 1) → Bool) → ℂ) :
    ∏ S, F S = (∏ S' : Fin K → Bool, F (Fin.cons true S')) * ∏ S' : Fin K → Bool, F (Fin.cons false S') := by
  rw [← Equiv.prod_comp (Fin.consEquiv (fun _ : Fin (K + 1) => Bool)), Fintype.prod_prod_type,
    Fintype.prod_bool]
  rfl

/-- closed form: the recursive cube is the product over all vertices with the pattern `cq`. -/
theorem claim_block_deletion_cube_closed {A : Type*} [AddCommMonoid A] :
    ∀ (K : ℕ) (h : Fin K → A) (φ : A → ℂ) (y : A),
    claim_block_deletion_cube K h φ y =
      ∏ S : Fin K → Bool, claim_block_deletion_cq S (φ (y + ∑ i, if S i then h i else 0)) := by
  intro K
  induction K with
  | zero => intro h φ y; simp [claim_block_deletion_cube, claim_block_deletion_cq]
  | succ K ih =>
    intro h φ y
    show claim_block_deletion_cube K (Fin.tail h) (claim_block_deletion_dstep (h 0) φ) y = _
    rw [ih, claim_block_deletion_prod_cons]
    simp only [claim_block_deletion_dstep, claim_block_deletion_cq_mul, Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun S' _ => ?_
      unfold claim_block_deletion_cq
      rw [claim_block_deletion_card_cons_false]
      simp only [if_true, zero_add, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
      have e : ∀ X : A, y + (h 0 + X) = y + X + h 0 := fun X => by abel
      simp only [e]
    · refine Finset.prod_congr rfl fun S' _ => ?_
      unfold claim_block_deletion_cq
      rw [claim_block_deletion_card_cons_false]
      simp only [Bool.false_eq_true, if_false, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Fin.tail, zero_add, add_zero]
      simp only [show ∀ n : ℕ, 1 + n = n + 1 from fun n => by ring, Nat.even_add_one]
      split_ifs <;> simp

theorem claim_block_deletion_cube_norm (K : ℕ) (h : Fin K → ℤ) (φ : ℤ → ℂ)
    (hφ : ∀ z, ‖φ z‖ ≤ 1) (y : ℤ) : ‖claim_block_deletion_cube K h φ y‖ ≤ 1 := by
  rw [claim_block_deletion_cube_closed, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun S _ => by rw [claim_block_deletion_cq_norm]; exact hφ _)

theorem claim_block_deletion_cube_norm' {A : Type*} [AddCommMonoid A] (K : ℕ) (h : Fin K → A)
    (φ : A → ℂ) (hφ : ∀ z, ‖φ z‖ ≤ 1) (y : A) : ‖claim_block_deletion_cube K h φ y‖ ≤ 1 := by
  rw [claim_block_deletion_cube_closed, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun S _ => by rw [claim_block_deletion_cq_norm]; exact hφ _)

theorem claim_block_deletion_cube_prod (K : ℕ) (h : Fin K → ℤ) {ι : Type*} (P : Finset ι)
    (φ : ι → ℤ → ℂ) (y : ℤ) :
    claim_block_deletion_cube K h (fun z => ∏ p ∈ P, φ p z) y =
      ∏ p ∈ P, claim_block_deletion_cube K h (φ p) y := by
  simp_rw [claim_block_deletion_cube_closed, claim_block_deletion_cq_prod]
  exact Finset.prod_comm

/-- (PROVED) pairing cancellation: if a unimodular factor is invariant under the `j`-th direction at
every vertex of the face `S j = false`, its cube is one. -/
theorem claim_block_deletion_cube_cancel (K : ℕ) (h : Fin K → ℤ) (φ : ℤ → ℂ)
    (hφ : ∀ z, ‖φ z‖ = 1) (j : Fin K) (y : ℤ)
    (hinv : ∀ S : Fin K → Bool, S j = false →
      φ (y + (∑ i, if S i then h i else 0) + h j) = φ (y + ∑ i, if S i then h i else 0)) :
    claim_block_deletion_cube K h φ y = 1 := by
  rw [claim_block_deletion_cube_closed]
  -- the partner `T = U[j := true]` of a vertex `U` with `U j = false`
  have hvert : ∀ U : Fin K → Bool, U j = false →
      y + (∑ i, if Function.update U j true i then h i else 0)
        = y + (∑ i, if U i then h i else 0) + h j := by
    intro U hU
    have : ∀ i, (if Function.update U j true i then h i else 0)
        = (if U i then h i else 0) + (if i = j then h j else 0) := by
      intro i
      by_cases hij : i = j
      · subst hij; simp [hU]
      · simp [Function.update_of_ne hij, hij]
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]
    ring
  have hpar : ∀ U : Fin K → Bool, U j = false → ∀ z : ℂ, ‖z‖ = 1 →
      claim_block_deletion_cq (Function.update U j true) z * claim_block_deletion_cq U z = 1 := by
    intro U hU z hz
    have hset : Finset.univ.filter (fun i => Function.update U j true i = false) =
        (Finset.univ.filter (fun i => U i = false)).erase j := by
      ext i
      by_cases hij : i = j
      · subst hij; simp
      · simp [Function.update_of_ne hij, hij]
    have hmem : j ∈ Finset.univ.filter (fun i => U i = false) := by simp [hU]
    have hcard := Finset.card_erase_of_mem hmem
    obtain ⟨n, hn⟩ : ∃ n, (Finset.univ.filter (fun i => U i = false)).card = n + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 ⟨j, hmem⟩)).symm⟩
    have hz2 : z * (starRingEnd ℂ) z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
    have hc2 : (Finset.univ.filter (fun i => Function.update U j true i = false)).card = n := by
      rw [hset, hcard, hn, Nat.add_sub_cancel]
    unfold claim_block_deletion_cq
    simp only [hc2, hn, Nat.even_add_one]
    split_ifs with h1 <;> first | exact hz2 | (rw [mul_comm]; exact hz2)
  refine Finset.prod_involution (fun S _ => Function.update S j (!S j)) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro S _
    cases hS : S j
    · -- `S j = false`: partner is `S[j := true]`
      simp only [Bool.not_false]
      rw [hvert S hS, hinv S hS, mul_comm]
      exact hpar S hS _ (hφ _)
    · -- `S j = true`: `S = U[j := true]` with `U = S[j := false]`
      simp only [Bool.not_true]
      set U := Function.update S j false with hU
      have hUj : U j = false := by simp [hU]
      have hSU : S = Function.update U j true := by
        rw [hU, Function.update_idem]; exact (Function.update_eq_self_iff.2 hS.symm).symm
      rw [hSU, hvert U hUj, hinv U hUj]
      exact hpar U hUj _ (hφ _)
  · intro S _ _ hc
    have := congrFun hc j
    simp at this
  · intro S _
    simp [Function.update_idem]

/-- (PROVED) the digit sum of the low `max E` digits is the sum over the blocks between consecutive
elements of `E`. -/
theorem claim_block_deletion_blocks (b : ℕ) (hb : 2 ≤ b) (n : ℕ) (E : Finset ℕ) :
    ∑ v ∈ E, (Nat.digits b (n % b ^ v / b ^ ((E.filter (· < v)).sup id))).sum
      = (Nat.digits b (n % b ^ (E.sup id))).sum := by
  induction E using Finset.induction_on_max with
  | empty => simp [Nat.mod_one]
  | insert a E hlt ih =>
    have haE : a ∉ E := fun h => lt_irrefl a (hlt a h)
    rw [Finset.sum_insert haE]
    have hf : (insert a E).filter (· < a) = E := by
      ext v; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h2 (h1 ▸ lt_irrefl a)
        · exact h1
      · intro hv; exact ⟨Or.inr hv, hlt v hv⟩
    have hg : ∀ v ∈ E, (insert a E).filter (· < v) = E.filter (· < v) := by
      intro v hv; ext w; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (h1 ▸ h2) (not_lt.2 (hlt v hv).le)
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
    rw [Finset.sum_congr rfl (fun v hv => by rw [hg v hv]), ih, hf]
    have hle : E.sup id ≤ a := Finset.sup_le fun v hv => (hlt v hv).le
    have hsup : (insert a E).sup id = a := by
      rw [Finset.sup_insert]; exact max_eq_left hle
    rw [hsup, claim_block_deletion_digits_split b hb (E.sup id) (n % b ^ a),
      Nat.mod_mod_of_dvd n (pow_dvd_pow b hle)]
    ring

/-! ## Sample-level objects of INT §8 -/

section sample
open scoped Classical

variable (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ)

/-- `⌊P(z_ω)/Q⌋`. -/
noncomputable def claim_block_deletion_m (ω : Fin N → Bool) : ℤ :=
  ct.P.eval (ct.zc s x M u t t' ω) / (ct.Q : ℤ)
/-- the slope `a_ω = P'(z_ω)`. -/
noncomputable def claim_block_deletion_a (ω : Fin N → Bool) : ℤ :=
  (derivative ct.P).eval (ct.zc s x M u t t' ω)

/-- the `y`-function of `tAff`: product over corners of the affine phases with polynomial twist. -/
noncomputable def claim_block_deletion_F (γ : ℝ) (Rp : ℝ[X]) : ℤ → ℂ := fun y =>
  ∏ ω : Fin N → Bool, cpow ω (Spec.e (γ * (Spec.sb ct.b ((claim_block_deletion_m ct s x M u t t' ω
    + claim_block_deletion_a ct s x M u t t' ω * y) % (ct.Q : ℤ)) : ℝ)
    + Rp.eval (((ct.zc s x M u t t' ω + (ct.Q : ℤ) * y : ℤ)) : ℝ)))

/-- the digit part (no polynomial twist). -/
noncomputable def claim_block_deletion_F0 (γ : ℝ) : ℤ → ℂ := fun y =>
  ∏ ω : Fin N → Bool, cpow ω (Spec.e (γ * (Spec.sb ct.b ((claim_block_deletion_m ct s x M u t t' ω
    + claim_block_deletion_a ct s x M u t t' ω * y) % (ct.Q : ℤ)) : ℝ)))

/-- the total polynomial twist `∑_ω ±R(z_ω + Q y)` as a polynomial in `y`. -/
noncomputable def claim_block_deletion_Spoly (Rp : ℝ[X]) : ℝ[X] :=
  ∑ ω : Fin N → Bool, Polynomial.C ((-1 : ℝ) ^ (Finset.univ.filter (fun i => ω i = true)).card) *
    Rp.comp (Polynomial.C ((ct.Q : ℕ) : ℝ) * Polynomial.X
      + Polynomial.C ((ct.zc s x M u t t' ω : ℤ) : ℝ))

/-- the predecessor of `v` among the block endpoints (`0` for the lowest one). -/
noncomputable def claim_block_deletion_prev (ℓ : ℝ) (v : ℕ) : ℕ := ((ct.endpts ℓ).filter (· < v)).sup id

/-- the factor of the block `(ω, v)`: digits `[prev v, v)` of `(⌊P(z_ω)/Q⌋ + a_ω y) mod Q`, with the
conjugation of corner `ω`. -/
noncomputable def claim_block_deletion_phi (γ ℓ : ℝ) (p : (Fin N → Bool) × ℕ) : ℤ → ℂ := fun y =>
  cpow p.1 (Spec.e (γ * ((Nat.digits ct.b ((((claim_block_deletion_m ct s x M u t t' p.1
    + claim_block_deletion_a ct s x M u t t' p.1 * y) % (ct.Q : ℤ)).toNat % ct.b ^ p.2)
      / ct.b ^ claim_block_deletion_prev ct ℓ p.2)).sum : ℝ)))

/-- the retained block (INT §7 ¶1, §8): corner zero, the block ending at `B` (for large `ν` its
lower edge is `B - ℓ''`). -/
noncomputable def claim_block_deletion_g (γ ℓ : ℝ) : ℤ → ℂ :=
  claim_block_deletion_phi ct s x M u t t' γ ℓ ((fun _ => false), ct.B)

/-- the deleted blocks: all `(corner, endpoint)` except the retained one. -/
noncomputable def claim_block_deletion_del (ℓ : ℝ) : Finset ((Fin N → Bool) × ℕ) :=
  ((Finset.univ : Finset (Fin N → Bool)) ×ˢ ct.endpts ℓ).filter
    (fun p => ¬ (p.1 = (fun _ => false) ∧ p.2 = ct.B))

/-- the differencing steps in `y` (INT §8 ¶1): one per block `(corner, block ending at v)` except the
retained one (corner zero, ending at `B`), the block ending at `v0` being the bottom block, then
`D + 2` unrestricted steps. -/
noncomputable def claim_block_deletion_steps (ℓ : ℝ) (D : ℕ) : List (Option ((Fin N → Bool) × ℕ)) :=
  ((claim_block_deletion_del ct (N := N) ℓ).toList.map some) ++ List.replicate (D + 2) none

/-- the number `K'` of `y`-steps. -/
noncomputable def claim_block_deletion_K (ℓ : ℝ) (D : ℕ) : ℕ :=
  (claim_block_deletion_steps ct (N := N) ℓ D).length

/-- the draw set of one step: `[0, J)` (unrestricted), multiples of `V0` (bottom block), or
`‖a_ω t / b^v‖ ≤ L^{-1-ρ}/10` (block of corner `ω` ending at `v`). -/
noncomputable def claim_block_deletion_Tstep (ℓ ρ : ℝ) : Option ((Fin N → Bool) × ℕ) → Finset ℤ
  | none => (Finset.range ct.J).image (fun τ : ℕ => (τ : ℤ))
  | some p =>
    if p.2 = ct.v0 ℓ then
      ((Finset.range ct.J).filter (fun τ => ct.b ^ ct.v0 ℓ ∣ τ)).image (fun τ : ℕ => (τ : ℤ))
    else
      ((Finset.range ct.J).filter (fun τ : ℕ =>
        dist1 ((claim_block_deletion_a ct s x M u t t' p.1 : ℝ) * τ / (ct.b : ℝ) ^ p.2)
          ≤ (ct.L ℓ : ℝ) ^ (-1 - ρ) / 10)).image (fun τ : ℕ => (τ : ℤ))

noncomputable def claim_block_deletion_T (ℓ ρ : ℝ) (D : ℕ) :
    Fin (claim_block_deletion_K ct (N := N) ℓ D) → Finset ℤ :=
  fun i => claim_block_deletion_Tstep ct s x M u t t' ℓ ρ ((claim_block_deletion_steps ct ℓ D).get i)

/-- the draw law of each step: uniform on its draw set. -/
noncomputable def claim_block_deletion_π (ℓ ρ : ℝ) (D : ℕ) :
    Fin (claim_block_deletion_K ct (N := N) ℓ D) → ℤ → ℝ :=
  fun i τ => if τ ∈ claim_block_deletion_T ct s x M u t t' ℓ ρ D i then
    ((claim_block_deletion_T ct s x M u t t' ℓ ρ D i).card : ℝ)⁻¹ else 0

/-- projected directions `α_i = a_0 h_i / U`. -/
noncomputable def claim_block_deletion_alpha {K : ℕ} (h : Fin K → ℤ) : Fin K → ℝ :=
  fun i => (claim_block_deletion_a ct s x M u t t' (fun _ => false) : ℝ) * h i / (ct.b : ℝ) ^ ct.B

end sample

/-- the retained block read on the circle: `θ ↦ e(γ s_b(⌊L {θ}⌋))`, `L = b^{Lx}`. -/
noncomputable def claim_block_deletion_gU (b : ℕ) (γ : ℝ) (Lx : ℕ) : ℝ → ℂ := fun θ =>
  Spec.e (γ * (Spec.sb b ⌊(b : ℝ) ^ Lx * Int.fract θ⌋ : ℝ))

/-- the cube with the base replaced by uniform (INT §8 ¶3), as the average over the fine grid
`θ = (x + r/L)/L`, `0 ≤ x, r < L` (within `O(2^K/L)` of the integral over `[0,1)`). -/
noncomputable def claim_block_deletion_Phi (b : ℕ) (γ : ℝ) (Lx K : ℕ) (α : Fin K → ℝ) : ℂ :=
  ((b ^ Lx : ℕ) : ℂ)⁻¹ * ∑ r ∈ Finset.range (b ^ Lx), (((b ^ Lx : ℕ) : ℂ)⁻¹ *
    ∑ x ∈ Finset.range (b ^ Lx), claim_block_deletion_cube K α (claim_block_deletion_gU b γ Lx)
      (((x : ℝ) + (r : ℝ) / (b ^ Lx : ℕ)) / (b ^ Lx : ℕ)))

/-- integer parts of the scaled directions, `⌊L α_i⌋ mod L`. -/
noncomputable def claim_block_deletion_nvec (b : ℕ) (Lx K : ℕ) (α : Fin K → ℝ) :
    Fin K → ZMod (b ^ Lx) :=
  fun i => ((⌊(b : ℝ) ^ Lx * α i⌋ : ℤ) : ZMod (b ^ Lx))

/-- the absolute uniform base mean of the `K`-cube with integer directions `n` and carry array `κ`
(the summand of `cubeCarry`). -/
noncomputable def claim_block_deletion_base (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K : ℕ)
    (n : Fin K → ZMod (b ^ Lx)) (κ : (Fin K → Bool) → ℕ) : ℝ :=
  haveI : NeZero (b ^ Lx) := ⟨pow_ne_zero _ (by omega)⟩
  ‖((b ^ Lx : ℕ) : ℂ)⁻¹ * ∑ x : ZMod (b ^ Lx), ∏ ω : Fin K → Bool,
      cpow ω (Spec.e (γ * ((Nat.digits b (cvert x n ω + (κ ω : ZMod (b ^ Lx))).val).sum : ℝ)))‖

theorem claim_block_deletion_cubeCarry_eq (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K : ℕ)
    [NeZero (b ^ Lx)] (κ : (Fin K → Bool) → ℕ) :
    cubeCarry b hb γ Lx K κ = ((b ^ Lx : ℕ) : ℝ)⁻¹ ^ K *
      ∑ n : Fin K → ZMod (b ^ Lx), claim_block_deletion_base b hb γ Lx K n κ := rfl

/-- (PROVED) the vertex value: `⌊L {(x+φ)/L + a}⌋ = (x + k + ⌊φ + f⌋) mod L` when `L a = k + f`. -/
theorem claim_block_deletion_floor_vertex (L : ℕ) (hL : 1 ≤ L) (x : ℕ) (φ : ℝ) (a : ℝ) (k : ℤ)
    (fr : ℝ) (ha : (L : ℝ) * a = k + fr) :
    ⌊(L : ℝ) * Int.fract (((x : ℝ) + φ) / L + a)⌋ = ((x : ℤ) + k + ⌊φ + fr⌋) % (L : ℤ) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set w : ℝ := ((x : ℝ) + φ) / L + a with hw
  have hLw : (L : ℝ) * w = (((x : ℤ) + k : ℤ) : ℝ) + (φ + fr) := by
    rw [hw, mul_add, mul_div_cancel₀ _ hLr.ne', ha]; push_cast; ring
  have hT : ⌊(L : ℝ) * Int.fract w⌋ = ((x : ℤ) + k + ⌊φ + fr⌋) - L * ⌊w⌋ := by
    rw [Int.fract, mul_sub, show (L : ℝ) * (⌊w⌋ : ℝ) = (((L : ℤ) * ⌊w⌋ : ℤ) : ℝ) by push_cast; ring,
      Int.floor_sub_intCast, hLw, Int.floor_intCast_add]
  have h0 : 0 ≤ ⌊(L : ℝ) * Int.fract w⌋ :=
    Int.floor_nonneg.2 (mul_nonneg hLr.le (Int.fract_nonneg w))
  have h1 : ⌊(L : ℝ) * Int.fract w⌋ < L := by
    rw [Int.floor_lt]
    push_cast
    have := Int.fract_lt_one w
    nlinarith
  rw [hT] at h0 h1 ⊢
  have : ((x : ℤ) + k + ⌊φ + fr⌋) % (L : ℤ)
      = (((x : ℤ) + k + ⌊φ + fr⌋) - L * ⌊w⌋ + L * ⌊w⌋) % (L : ℤ) := by ring_nf
  rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]

theorem claim_block_deletion_cq_cpow {K : ℕ} (S : Fin K → Bool) (z : ℂ) :
    claim_block_deletion_cq S z = if Even K then cpow S z else (starRingEnd ℂ) (cpow S z) := by
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K)))
    (fun i : Fin K => S i = true)
  simp only [Finset.card_univ, Fintype.card_fin, Bool.not_eq_true] at hc
  have hpar : Even K ↔ (Even (Finset.univ.filter (fun i => S i = true)).card ↔
      Even (Finset.univ.filter (fun i => S i = false)).card) := by
    have := Nat.even_add (m := (Finset.univ.filter (fun i => S i = true)).card)
      (n := (Finset.univ.filter (fun i => S i = false)).card)
    rw [hc] at this; exact this
  unfold claim_block_deletion_cq cpow
  by_cases h1 : Even (Finset.univ.filter (fun i => S i = true)).card <;>
    by_cases h2 : Even (Finset.univ.filter (fun i => S i = false)).card <;>
    simp [h1, h2, hpar]

/-- (d1) PROVED, deterministic (INT §8 ¶3 "Multiply base and directions by `L` and separate integers
and fractional parts. Given the fractions, the base integer is uniform modulo L and there are
boundedly many possible arrays of vertex carries. After taking absolute base means bound by the sum
over all these arrays"). -/
theorem claim_block_deletion_carry (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K : ℕ) (α : Fin K → ℝ) :
    ‖claim_block_deletion_Phi b γ Lx K α‖ ≤
      ∑ κ : (Fin K → Bool) → Fin (K + 1),
        claim_block_deletion_base b hb γ Lx K (claim_block_deletion_nvec b Lx K α) (fun ω => (κ ω : ℕ)) := by
  set L : ℕ := b ^ Lx with hLdef
  have hL : 1 ≤ L := Nat.one_le_pow _ _ (by omega)
  have : NeZero L := ⟨by omega⟩
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set Sκ := ∑ κ : (Fin K → Bool) → Fin (K + 1),
    claim_block_deletion_base b hb γ Lx K (claim_block_deletion_nvec b Lx K α) (fun ω => (κ ω : ℕ))
  have hbase0 : ∀ n κ, 0 ≤ claim_block_deletion_base b hb γ Lx K n κ := fun n κ => by
    unfold claim_block_deletion_base; positivity
  -- one grid offset `r`
  have hinner : ∀ r ∈ Finset.range L, ‖((L : ℂ))⁻¹ * ∑ x ∈ Finset.range L,
      claim_block_deletion_cube K α (claim_block_deletion_gU b γ Lx)
        (((x : ℝ) + (r : ℝ) / L) / L)‖ ≤ Sκ := by
    intro r hr
    have hrL : r < L := Finset.mem_range.1 hr
    set φ : ℝ := (r : ℝ) / L with hφ
    have hφ0 : 0 ≤ φ := by positivity
    have hφ1 : φ < 1 := by rw [hφ, div_lt_one hLr]; exact_mod_cast hrL
    set fr : (Fin K → Bool) → ℝ := fun S => ∑ i, if S i then Int.fract ((L : ℝ) * α i) else 0
    set kk : (Fin K → Bool) → ℤ := fun S => ∑ i, if S i then ⌊(L : ℝ) * α i⌋ else 0
    set κS : (Fin K → Bool) → ℤ := fun S => ⌊φ + fr S⌋
    have hfr0 : ∀ S, 0 ≤ fr S := fun S =>
      Finset.sum_nonneg fun i _ => by split_ifs <;> simp [Int.fract_nonneg]
    have hfrK : ∀ S, fr S ≤ K := fun S => by
      calc fr S ≤ ∑ _i : Fin K, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            split_ifs
            · exact (Int.fract_lt_one _).le
            · norm_num
        _ = K := by simp
    have hκ0 : ∀ S, 0 ≤ κS S := fun S => Int.floor_nonneg.2 (by linarith [hfr0 S])
    have hκK : ∀ S, κS S < K + 1 := fun S => by
      show ⌊φ + fr S⌋ < K + 1
      rw [Int.floor_lt]; push_cast; linarith [hfrK S]
    set κf : (Fin K → Bool) → Fin (K + 1) := fun S => ⟨(κS S).toNat, by
      have := hκK S; have := hκ0 S; omega⟩
    -- the base mean at the carry array `κf`
    have hval : ∀ (x : ℕ) (S : Fin K → Bool),
        (cvert (x : ZMod L) (claim_block_deletion_nvec b Lx K α) S + ((κf S : ℕ) : ZMod L)).val
          = (((x : ℤ) + kk S + κS S) % (L : ℤ)).toNat := by
      intro x S
      have hcast : cvert (x : ZMod L) (claim_block_deletion_nvec b Lx K α) S + ((κf S : ℕ) : ZMod L)
          = ((((x : ℤ) + kk S + κS S) : ℤ) : ZMod L) := by
        unfold cvert claim_block_deletion_nvec
        have hκc : (((κf S : ℕ) : ℤ)) = κS S := Int.toNat_of_nonneg (hκ0 S)
        simp only [kk]
        push_cast
        rw [← hκc]
        push_cast
        congr 2
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp [hLdef]
      rw [hcast]
      have := ZMod.val_intCast (n := L) ((x : ℤ) + kk S + κS S)
      omega
    have hvert : ∀ (x : ℕ) (S : Fin K → Bool),
        claim_block_deletion_gU b γ Lx (((x : ℝ) + φ) / L + ∑ i, if S i then α i else 0)
          = Spec.e (γ * ((Nat.digits b (cvert (x : ZMod L) (claim_block_deletion_nvec b Lx K α) S
              + ((κf S : ℕ) : ZMod L)).val).sum : ℝ)) := by
      intro x S
      unfold claim_block_deletion_gU
      have ha : (L : ℝ) * (∑ i, if S i then α i else 0) = (kk S : ℝ) + fr S := by
        simp only [kk, fr]
        push_cast
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        · rw [Int.floor_add_fract]
        · simp
      have hfl := claim_block_deletion_floor_vertex L hL x φ _ (kk S) (fr S) ha
      have hLb : ((b : ℝ) ^ Lx) = (L : ℝ) := by rw [hLdef]; push_cast; ring
      rw [hLb, hfl, hval]
      rfl
    have hP : ∀ x : ℕ, claim_block_deletion_cube K α (claim_block_deletion_gU b γ Lx)
        (((x : ℝ) + φ) / L) = if Even K then
          ∏ S : Fin K → Bool, cpow S (Spec.e (γ * ((Nat.digits b (cvert (x : ZMod L)
            (claim_block_deletion_nvec b Lx K α) S + ((κf S : ℕ) : ZMod L)).val).sum : ℝ)))
        else (starRingEnd ℂ) (∏ S : Fin K → Bool, cpow S (Spec.e (γ * ((Nat.digits b
          (cvert (x : ZMod L) (claim_block_deletion_nvec b Lx K α) S
            + ((κf S : ℕ) : ZMod L)).val).sum : ℝ)))) := by
      intro x
      rw [claim_block_deletion_cube_closed]
      simp_rw [hvert, claim_block_deletion_cq_cpow]
      split_ifs
      · rfl
      · rw [map_prod]
    set Fz : ZMod L → ℂ := fun y => ∏ S : Fin K → Bool, cpow S (Spec.e (γ * ((Nat.digits b
          (cvert y (claim_block_deletion_nvec b Lx K α) S + ((κf S : ℕ) : ZMod L)).val).sum : ℝ)))
    have hsum : ∑ y : ZMod L, Fz y = ∑ x ∈ Finset.range L, Fz (x : ZMod L) := by
      rw [← sum_zmod_eq_range L (fun j => Fz (j : ZMod L))]
      simp
    have hbase : claim_block_deletion_base b hb γ Lx K (claim_block_deletion_nvec b Lx K α)
        (fun S => (κf S : ℕ)) = ‖((L : ℂ))⁻¹ * ∑ x ∈ Finset.range L, Fz (x : ZMod L)‖ := by
      rw [← hsum]; rfl
    have hle : claim_block_deletion_base b hb γ Lx K (claim_block_deletion_nvec b Lx K α)
        (fun S => (κf S : ℕ)) ≤ Sκ :=
      Finset.single_le_sum (f := fun κ : (Fin K → Bool) → Fin (K + 1) =>
        claim_block_deletion_base b hb γ Lx K (claim_block_deletion_nvec b Lx K α)
          (fun ω => (κ ω : ℕ))) (fun κ _ => hbase0 _ _) (Finset.mem_univ κf)
    refine le_trans (le_of_eq ?_) hle
    rw [hbase]
    simp_rw [hP]
    split_ifs
    · rfl
    · simp only [norm_mul, ← map_sum, Complex.norm_conj]
      rfl
  -- average over `r`
  unfold claim_block_deletion_Phi
  rw [← hLdef]
  calc ‖((L : ℂ))⁻¹ * ∑ r ∈ Finset.range L, (((L : ℂ))⁻¹ * ∑ x ∈ Finset.range L,
        claim_block_deletion_cube K α (claim_block_deletion_gU b γ Lx) (((x : ℝ) + (r : ℝ) / L) / L))‖
      ≤ ((L : ℝ))⁻¹ * ∑ r ∈ Finset.range L, Sκ := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hinner))
          (by positivity)
    _ = Sκ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

theorem claim_block_deletion_E_sum {K : ℕ} (T : Fin K → Finset ℤ) (π : Fin K → ℤ → ℝ)
    {ι : Type*} (S : Finset ι) (f : ι → (Fin K → ℤ) → ℝ) :
    claim_block_deletion_E T π (fun h => ∑ j ∈ S, f j h) =
      ∑ j ∈ S, claim_block_deletion_E T π (f j) := by
  unfold claim_block_deletion_E
  simp_rw [Finset.mul_sum]
  conv_lhs => arg 2; ext t; rw [Finset.sum_comm]
  exact Finset.sum_comm

theorem claim_block_deletion_E_smul {K : ℕ} (T : Fin K → Finset ℤ) (π : Fin K → ℤ → ℝ)
    (c : ℝ) (f : (Fin K → ℤ) → ℝ) :
    claim_block_deletion_E T π (fun h => f h * c) = claim_block_deletion_E T π f * c := by
  unfold claim_block_deletion_E
  simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- (d) PROVED from (d1) and a density bound: the expected uniform cube is at most the density
times the sum over carry arrays of `cubeCarry`. -/
theorem claim_block_deletion_d (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K : ℕ) [NeZero (b ^ Lx)] (T : Fin K → Finset ℤ)
    (π : Fin K → ℤ → ℝ) (h0 : ∀ i t, 0 ≤ π i t) (α : (Fin K → ℤ) → (Fin K → ℝ)) (Dn : ℝ)
    (hD : ∀ n : Fin K → ZMod (b ^ Lx), claim_block_deletion_E T π
      (fun h => if claim_block_deletion_nvec b Lx K (α h) = n then 1 else 0)
        ≤ Dn * ((b ^ Lx : ℕ) : ℝ)⁻¹ ^ K) :
    claim_block_deletion_E T π (fun h => ‖claim_block_deletion_Phi b γ Lx K (α h)‖) ≤
      Dn * ∑ κ : (Fin K → Bool) → Fin (K + 1), cubeCarry b hb γ Lx K (fun ω => (κ ω : ℕ)) := by
  set base := fun n (κ : (Fin K → Bool) → Fin (K + 1)) =>
    claim_block_deletion_base b hb γ Lx K n (fun ω => (κ ω : ℕ)) with hbase
  have hb0 : ∀ n κ, 0 ≤ base n κ := fun n κ => by simp only [hbase, claim_block_deletion_base]; positivity
  have h1 := claim_block_deletion_E_mono T π h0
    (fun h => ‖claim_block_deletion_Phi b γ Lx K (α h)‖)
    (fun h => ∑ κ : (Fin K → Bool) → Fin (K + 1),
      claim_block_deletion_base b hb γ Lx K (claim_block_deletion_nvec b Lx K (α h))
        (fun ω => (κ ω : ℕ)))
    (fun t _ t' _ => claim_block_deletion_carry b hb γ Lx K (α (t - t')))
  refine h1.trans ?_
  have hrw : (fun h => ∑ κ : (Fin K → Bool) → Fin (K + 1),
      claim_block_deletion_base b hb γ Lx K (claim_block_deletion_nvec b Lx K (α h))
        (fun ω => (κ ω : ℕ))) =
      fun h => ∑ κ : (Fin K → Bool) → Fin (K + 1), ∑ n : Fin K → ZMod (b ^ Lx),
        (if claim_block_deletion_nvec b Lx K (α h) = n then 1 else 0) * base n κ := by
    funext h
    refine Finset.sum_congr rfl fun κ _ => ?_
    simp [hbase]
  rw [hrw, claim_block_deletion_E_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun κ _ => ?_
  rw [claim_block_deletion_E_sum, claim_block_deletion_cubeCarry_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [claim_block_deletion_E_smul]
  calc _ ≤ Dn * ((b ^ Lx : ℕ) : ℝ)⁻¹ ^ K * base n κ := mul_le_mul_of_nonneg_right (hD n) (hb0 n κ)
    _ = _ := by simp only [hbase]; ring

/-! ## Sample-level lemmas (PROVED) -/

theorem claim_block_deletion_F_eq (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (γ : ℝ) (Rp : ℝ[X]) (y : ℤ) :
    claim_block_deletion_F ct s x M u t t' γ Rp y =
      Spec.e ((claim_block_deletion_Spoly ct s x M u t t' Rp).eval (y : ℝ)) *
        claim_block_deletion_F0 ct s x M u t t' γ y := by
  unfold claim_block_deletion_F claim_block_deletion_F0
  simp_rw [H4.e_add, GCSAux.cpow_mul, Finset.prod_mul_distrib, cpow_e, prod_e]
  rw [mul_comm]
  congr 2
  simp only [claim_block_deletion_Spoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun ω _ => ?_
  push_cast
  ring_nf

theorem claim_block_deletion_tAff_eq (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (γ : ℝ) (Rp : ℝ[X])
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) :
    claim_block_deletion_tAff ct s γ Rp x M u t t' =
      ‖avg ct.Y (claim_block_deletion_F ct s x M u t t' γ Rp)‖ := by
  unfold claim_block_deletion_tAff avg
  rw [Ico_sum_eq_range]
  rfl

theorem claim_block_deletion_F_norm (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (γ : ℝ) (Rp : ℝ[X]) (y : ℤ) :
    ‖claim_block_deletion_F ct s x M u t t' γ Rp y‖ ≤ 1 := by
  unfold claim_block_deletion_F
  rw [norm_prod, Finset.prod_eq_one (fun ω _ => by rw [GCSAux.norm_cpow, H4.norm_e])]

theorem claim_block_deletion_Spoly_deg (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (Rp : ℝ[X]) :
    (claim_block_deletion_Spoly ct s x M u t t' Rp).natDegree ≤ Rp.natDegree := by
  unfold claim_block_deletion_Spoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro ω _
  refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans ?_)
  have : (Polynomial.C ((ct.Q : ℕ) : ℝ) * Polynomial.X
      + Polynomial.C ((ct.zc s x M u t t' ω : ℤ) : ℝ)).natDegree ≤ 1 := Polynomial.natDegree_linear_le
  calc Rp.natDegree * _ ≤ Rp.natDegree * 1 := Nat.mul_le_mul_left _ this
    _ = _ := mul_one _

theorem claim_block_deletion_endpts_sup (ct : Ctx) (ℓ : ℝ) : (ct.endpts ℓ).sup id = ct.A := by
  apply le_antisymm
  · refine Finset.sup_le fun v hv => ?_
    unfold Ctx.endpts at hv
    rcases Finset.mem_insert.1 hv with h | h
    · exact h.le
    · have := (Finset.mem_filter.1 h).1; simp only [Finset.mem_range] at this; simp; omega
  · exact Finset.le_sup (f := id) (Finset.mem_insert_self _ _)

theorem claim_block_deletion_cpow_prod {K : ℕ} (ω : Fin K → Bool) {ι : Type*} (P : Finset ι)
    (f : ι → ℂ) : cpow ω (∏ p ∈ P, f p) = ∏ p ∈ P, cpow ω (f p) := by
  unfold cpow; split_ifs <;> simp [map_prod]

/-- (PROVED) the digit part is the product of the block factors over all `(corner, endpoint)`. -/
theorem claim_block_deletion_F0_eq (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (s : Sched ct.H N) (x : ℤ)
    (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (γ ℓ : ℝ) (y : ℤ) :
    claim_block_deletion_F0 ct s x M u t t' γ y =
      ∏ p ∈ (Finset.univ : Finset (Fin N → Bool)) ×ˢ ct.endpts ℓ,
        claim_block_deletion_phi ct s x M u t t' γ ℓ p y := by
  unfold claim_block_deletion_F0 claim_block_deletion_phi
  rw [Finset.prod_product]
  refine Finset.prod_congr rfl fun ω _ => ?_
  rw [← claim_block_deletion_cpow_prod, prod_e, ← Finset.mul_sum]
  congr 3
  have hQ : (0 : ℤ) < ct.Q := by exact_mod_cast pow_pos (by omega : 0 < ct.b) _
  have hzn : ∀ w : ℤ, (w % (ct.Q : ℤ)).toNat < ct.b ^ ct.A := by
    intro w
    have h0 : 0 ≤ w % (ct.Q : ℤ) := Int.emod_nonneg _ hQ.ne'
    have h1 : w % (ct.Q : ℤ) < ct.Q := Int.emod_lt_of_pos _ hQ
    have : ((w % (ct.Q : ℤ)).toNat : ℤ) < (ct.Q : ℤ) := by rw [Int.toNat_of_nonneg h0]; exact h1
    exact_mod_cast this
  symm
  rw [← Nat.cast_sum]
  congr 1
  dsimp only
  unfold claim_block_deletion_prev
  rw [claim_block_deletion_blocks ct.b hb, claim_block_deletion_endpts_sup, Nat.mod_eq_of_lt (hzn _)]
  rfl

theorem claim_block_deletion_K_ge (ct : Ctx) (N : ℕ) (ℓ : ℝ) (D : ℕ) :
    D + 2 ≤ claim_block_deletion_K ct (N := N) ℓ D := by
  unfold claim_block_deletion_K claim_block_deletion_steps
  simp

theorem claim_block_deletion_K_le (ct : Ctx) (N : ℕ) (ℓ : ℝ) (D : ℕ) :
    claim_block_deletion_K ct (N := N) ℓ D ≤ 2 ^ N * (ct.endpts ℓ).card + D + 2 := by
  classical
  unfold claim_block_deletion_K claim_block_deletion_steps claim_block_deletion_del
  simp only [List.length_append, List.length_map, Finset.length_toList, List.length_replicate]
  have h1 := Finset.card_filter_le ((Finset.univ : Finset (Fin N → Bool)) ×ˢ ct.endpts ℓ)
    (fun p => ¬ (p.1 = (fun _ => false) ∧ p.2 = ct.B))
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at h1
  omega

theorem claim_block_deletion_Tstep_zero (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (ℓ ρ : ℝ) (hJ : 1 ≤ ct.J)
    (st : Option ((Fin N → Bool) × ℕ)) :
    (0 : ℤ) ∈ claim_block_deletion_Tstep ct s x M u t t' ℓ ρ st := by
  rcases st with _ | ⟨ω, v⟩
  · simp only [claim_block_deletion_Tstep, Finset.mem_image, Finset.mem_range]
    exact ⟨0, by omega, rfl⟩
  · simp only [claim_block_deletion_Tstep]
    split_ifs
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      exact ⟨0, ⟨by omega, dvd_zero _⟩, rfl⟩
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      refine ⟨0, ⟨by omega, ?_⟩, rfl⟩
      simp only [Nat.cast_zero, mul_zero, zero_div]
      have : dist1 0 = 0 := by simp [dist1]
      rw [this]; positivity

theorem claim_block_deletion_Tstep_bound (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (ℓ ρ : ℝ) (st : Option ((Fin N → Bool) × ℕ)) :
    ∀ τ ∈ claim_block_deletion_Tstep ct s x M u t t' ℓ ρ st, |τ| ≤ ct.J := by
  intro τ hτ
  rcases st with _ | ⟨ω, v⟩
  · simp only [claim_block_deletion_Tstep, Finset.mem_image, Finset.mem_range] at hτ
    obtain ⟨n, hn, rfl⟩ := hτ; simp; omega
  · simp only [claim_block_deletion_Tstep] at hτ
    split_ifs at hτ
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hτ
      obtain ⟨n, ⟨hn, _⟩, rfl⟩ := hτ; simp; omega
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hτ
      obtain ⟨n, ⟨hn, _⟩, rfl⟩ := hτ; simp; omega

theorem claim_block_deletion_π_nonneg (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (ℓ ρ : ℝ) (D : ℕ) (i) (τ : ℤ) :
    0 ≤ claim_block_deletion_π ct s x M u t t' ℓ ρ D i τ := by
  unfold claim_block_deletion_π; split_ifs <;> positivity

theorem claim_block_deletion_π_sum (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (ℓ ρ : ℝ) (D : ℕ) (hJ : 1 ≤ ct.J) (i) :
    ∑ τ ∈ claim_block_deletion_T ct s x M u t t' ℓ ρ D i,
      claim_block_deletion_π ct s x M u t t' ℓ ρ D i τ = 1 := by
  have hne : (0 : ℤ) ∈ claim_block_deletion_T ct s x M u t t' ℓ ρ D i :=
    claim_block_deletion_Tstep_zero ct s x M u t t' ℓ ρ hJ _
  have hc : ((claim_block_deletion_T ct s x M u t t' ℓ ρ D i).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨0, hne⟩).ne'
  unfold claim_block_deletion_π
  rw [Finset.sum_congr rfl (fun τ hτ => if_pos hτ), Finset.sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ hc]

theorem claim_block_deletion_cubeCarry_nonneg (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K : ℕ)
    (κ : (Fin K → Bool) → ℕ) : 0 ≤ cubeCarry b hb γ Lx K κ := by
  unfold cubeCarry; positivity

/-! ## The analytic sub-lemmas of INT §8 (stated; SORRY) -/

/-- (PROVED) two unimodular-bounded sequences agreeing off a set `bad` have close averages. -/
theorem claim_block_deletion_avg_close (Y : ℕ) (A B : ℤ → ℂ) (hA : ∀ z, ‖A z‖ ≤ 1)
    (hB : ∀ z, ‖B z‖ ≤ 1) (bad : Finset ℕ) (hgood : ∀ y : ℕ, y < Y → y ∉ bad → A y = B y)
    (E : ℝ) (hcard : (bad.card : ℝ) ≤ E * Y) (hE : 0 ≤ E) :
    ‖avg Y A‖ ≤ ‖avg Y B‖ + 2 * E := by
  have hdiff : ∀ y ∈ Finset.range Y, ‖A y - B y‖ ≤ if y ∈ bad then 2 else 0 := by
    intro y hy
    split_ifs with hyb
    · refine (norm_sub_le _ _).trans ?_
      linarith [hA y, hB y]
    · rw [hgood y (Finset.mem_range.1 hy) hyb, sub_self, norm_zero]
  have hsum : ∑ y ∈ Finset.range Y, (if y ∈ bad then (2 : ℝ) else 0)
      = 2 * (((Finset.range Y).filter (· ∈ bad)).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  have hsub : (((Finset.range Y).filter (· ∈ bad)).card : ℝ) ≤ bad.card := by
    exact_mod_cast Finset.card_le_card (fun y hy => (Finset.mem_filter.1 hy).2)
  have hkey : ‖avg Y A - avg Y B‖ ≤ 2 * E := by
    unfold avg
    rw [← mul_sub, ← Finset.sum_sub_distrib, Ico_sum_eq_range, norm_mul, norm_inv,
      Complex.norm_natCast]
    have h1 : ‖∑ y ∈ Finset.range Y, (A (y : ℤ) - B (y : ℤ))‖ ≤ 2 * E * Y := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hdiff).trans ?_)
      rw [hsum]; nlinarith
    rcases Nat.eq_zero_or_pos Y with hY | hY
    · subst hY; simp; positivity
    · have hYp : (0 : ℝ) < Y := by exact_mod_cast hY
      calc (Y : ℝ)⁻¹ * _ ≤ (Y : ℝ)⁻¹ * (2 * E * Y) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * E := by field_simp
  have := norm_le_norm_add_norm_sub' (avg Y A) (avg Y B)
  linarith

/-! ### Deterministic block invariance (PROVED) -/

theorem claim_block_deletion_dist1_sub (x y : ℝ) : dist1 (x - y) ≤ dist1 x + dist1 y := by
  unfold dist1
  calc |x - y - (round (x - y) : ℝ)| ≤ |x - y - ((round x - round y : ℤ) : ℝ)| := round_le _ _
    _ = |(x - round x) - (y - round y)| := by push_cast; ring_nf
    _ ≤ |x - round x| + |y - round y| := abs_sub _ _

theorem claim_block_deletion_dist1_le (N : ℤ) (w : ℕ) (hw : 0 < w) :
    (w : ℝ) * dist1 ((N : ℝ) / w) ≤ ((N % (w : ℤ) : ℤ) : ℝ) ∧
      (w : ℝ) * dist1 ((N : ℝ) / w) ≤ (w : ℝ) - ((N % (w : ℤ) : ℤ) : ℝ) := by
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hN := Int.emod_add_mul_ediv N (w : ℤ)
  set q := N / (w : ℤ)
  set r := N % (w : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast hw.ne')
  have hr1 : r < w := Int.emod_lt_of_pos _ (by exact_mod_cast hw)
  have hrr0 : (0 : ℝ) ≤ r := by exact_mod_cast hr0
  have hrr1 : (r : ℝ) < w := by exact_mod_cast hr1
  have hNw : (N : ℝ) / w = q + (r : ℝ) / w := by
    rw [← hN]; push_cast; field_simp; ring
  have h1 : dist1 ((N : ℝ) / w) ≤ (r : ℝ) / w := by
    unfold dist1
    refine (round_le _ q).trans (le_of_eq ?_)
    rw [hNw, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  have h2 : dist1 ((N : ℝ) / w) ≤ 1 - (r : ℝ) / w := by
    unfold dist1
    refine (round_le _ (q + 1)).trans (le_of_eq ?_)
    rw [hNw]; push_cast
    rw [show (q : ℝ) + r / w - (q + 1) = -(1 - r / w) by ring, abs_neg,
      abs_of_nonneg (by rw [sub_nonneg, div_le_one hwr]; exact hrr1.le)]
  constructor
  · calc (w : ℝ) * dist1 ((N : ℝ) / w) ≤ w * ((r : ℝ) / w) := mul_le_mul_of_nonneg_left h1 hwr.le
      _ = r := by field_simp
  · calc (w : ℝ) * dist1 ((N : ℝ) / w) ≤ w * (1 - (r : ℝ) / w) := mul_le_mul_of_nonneg_left h2 hwr.le
      _ = w - r := by field_simp

theorem claim_block_deletion_blk_shift (w R : ℕ) (hw : 0 < w) (N k d : ℤ)
    (h1 : |d| < N % (w : ℤ)) (h2 : |d| < w - N % (w : ℤ)) :
    ((N + ((w : ℤ) * R * k + d)) / w) % (R : ℤ) = (N / w) % (R : ℤ) := by
  have hw' : (w : ℤ) ≠ 0 := by exact_mod_cast hw.ne'
  have hN := Int.emod_add_mul_ediv N (w : ℤ)
  have e : N + ((w : ℤ) * R * k + d) = (N % (w : ℤ) + d) + (w : ℤ) * (N / w + R * k) := by
    linear_combination -hN
  rw [e, Int.add_mul_ediv_left _ _ hw', Int.ediv_eq_zero_of_lt (by linarith [neg_abs_le d])
    (by linarith [le_abs_self d]), zero_add, Int.add_mul_emod_self_left]

theorem claim_block_deletion_mod_mod (b A v : ℕ) (hb : 2 ≤ b) (hv : v ≤ A) (N : ℤ) :
    (N % ((b : ℤ) ^ A)).toNat % b ^ v = (N % ((b : ℤ) ^ v)).toNat := by
  have hbA : (0 : ℤ) < (b : ℤ) ^ A := by positivity
  have hbv : (0 : ℤ) < (b : ℤ) ^ v := by positivity
  have h0 : 0 ≤ N % ((b : ℤ) ^ A) := Int.emod_nonneg _ hbA.ne'
  have h0' : 0 ≤ N % ((b : ℤ) ^ v) := Int.emod_nonneg _ hbv.ne'
  have : (((N % ((b : ℤ) ^ A)).toNat % b ^ v : ℕ) : ℤ) = ((N % ((b : ℤ) ^ v)).toNat : ℤ) := by
    rw [Int.natCast_mod, Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h0']
    push_cast
    exact Int.emod_emod_of_dvd _ (pow_dvd_pow _ hv)
  exact_mod_cast this

theorem claim_block_deletion_blk_eq (b A v pv : ℕ) (hb : 2 ≤ b) (hpv : pv ≤ v) (hv : v ≤ A) (N : ℤ) :
    (N % ((b : ℤ) ^ A)).toNat % b ^ v / b ^ pv = ((N / (b : ℤ) ^ pv) % ((b : ℤ) ^ (v - pv))).toNat := by
  rw [claim_block_deletion_mod_mod b A v hb hv]
  set w : ℤ := (b : ℤ) ^ pv
  set R : ℤ := (b : ℤ) ^ (v - pv)
  have hw : 0 < w := by positivity
  have hR : 0 < R := by positivity
  have hV : (b : ℤ) ^ v = w * R := by rw [← pow_add]; congr 1; omega
  have h0 : 0 ≤ N % ((b : ℤ) ^ v) := Int.emod_nonneg _ (by positivity)
  have hq0 : 0 ≤ N % ((b : ℤ) ^ v) / w := Int.ediv_nonneg h0 hw.le
  have key : N % ((b : ℤ) ^ v) / w = (N / w) % R := by
    have hN := Int.emod_add_mul_ediv N (w * R)
    rw [hV]
    have e : N = N % (w * R) + w * (R * (N / (w * R))) := by linear_combination -hN
    have hlt : N % (w * R) / w < R := Int.ediv_lt_of_lt_mul hw (by
      have := Int.emod_lt_of_pos N (mul_pos hw hR); linarith)
    have hge : 0 ≤ N % (w * R) / w := Int.ediv_nonneg (Int.emod_nonneg _ (by positivity)) hw.le
    conv_rhs => rw [e]
    rw [Int.add_mul_ediv_left _ _ hw.ne', Int.add_mul_emod_self_left, Int.emod_eq_of_lt hge hlt]
  have : (((N % ((b : ℤ) ^ v)).toNat / b ^ pv : ℕ) : ℤ) = (((N / w) % R).toNat : ℤ) := by
    rw [Int.natCast_div, Int.toNat_of_nonneg h0, Int.toNat_of_nonneg (by rw [← key]; exact hq0)]
    push_cast
    exact key
  exact_mod_cast this

/-- (PROVED) a block of `N` is unchanged by a shift `δ` with `‖δ/b^v‖ ≤ η` when `N/b^{pv}` is
farther than `η b^{v-pv}` from an integer (the guard at the lower edge `pv`). -/
theorem claim_block_deletion_blk_inv (b A v pv : ℕ) (hb : 2 ≤ b) (hpv : pv ≤ v) (hv : v ≤ A)
    (N δ : ℤ) (η : ℝ) (hδ : dist1 ((δ : ℝ) / (b : ℝ) ^ v) ≤ η)
    (hN : η * (b : ℝ) ^ v / (b : ℝ) ^ pv < dist1 ((N : ℝ) / (b : ℝ) ^ pv)) :
    ((N + δ) % ((b : ℤ) ^ A)).toNat % b ^ v / b ^ pv = (N % ((b : ℤ) ^ A)).toNat % b ^ v / b ^ pv := by
  rw [claim_block_deletion_blk_eq b A v pv hb hpv hv, claim_block_deletion_blk_eq b A v pv hb hpv hv]
  congr 1
  have hbr : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hw : 0 < b ^ pv := pow_pos (by omega) _
  have hwr : (0 : ℝ) < (b : ℝ) ^ pv := by positivity
  have hVr : (0 : ℝ) < (b : ℝ) ^ v := by positivity
  set k : ℤ := round ((δ : ℝ) / (b : ℝ) ^ v) with hk
  set d : ℤ := δ - (b : ℤ) ^ v * k with hd
  have hV : (b : ℤ) ^ v = ((b ^ pv : ℕ) : ℤ) * ((b ^ (v - pv) : ℕ) : ℤ) := by
    push_cast; rw [← pow_add]; congr 1; omega
  have hδd : δ = ((b ^ pv : ℕ) : ℤ) * ((b ^ (v - pv) : ℕ) : ℤ) * k + d := by rw [hd, hV]; ring
  have hdr : (|d| : ℝ) ≤ (b : ℝ) ^ v * η := by
    have : ((|d| : ℤ) : ℝ) = (b : ℝ) ^ v * dist1 ((δ : ℝ) / (b : ℝ) ^ v) := by
      unfold dist1
      rw [← hk, hd]; push_cast
      rw [show (δ : ℝ) - (b : ℝ) ^ v * k = (b : ℝ) ^ v * ((δ : ℝ) / (b : ℝ) ^ v - k) by
        field_simp, abs_mul, abs_of_pos hVr]
    push_cast at this
    rw [this]; exact mul_le_mul_of_nonneg_left hδ hVr.le
  obtain ⟨h1, h2⟩ := claim_block_deletion_dist1_le N (b ^ pv) hw
  push_cast at h1 h2
  have hlt : (b : ℝ) ^ v * η < (b : ℝ) ^ pv * dist1 ((N : ℝ) / (b : ℝ) ^ pv) := by
    rw [div_lt_iff₀ hwr] at hN; linarith
  have e1 : |d| < N % ((b ^ pv : ℕ) : ℤ) := by
    have : ((|d| : ℤ) : ℝ) < ((N % ((b : ℤ) ^ pv) : ℤ) : ℝ) := by push_cast; linarith
    push_cast; exact_mod_cast this
  have e2 : |d| < ((b ^ pv : ℕ) : ℤ) - N % ((b ^ pv : ℕ) : ℤ) := by
    have : ((|d| : ℤ) : ℝ) < (((b : ℤ) ^ pv - N % ((b : ℤ) ^ pv) : ℤ) : ℝ) := by push_cast; linarith
    push_cast; exact_mod_cast this
  have := claim_block_deletion_blk_shift (b ^ pv) (b ^ (v - pv)) hw N k d e1 e2
  rw [hδd]
  push_cast at this ⊢
  exact this

theorem claim_block_deletion_prev_le (ct : Ctx) (ℓ : ℝ) (v : ℕ) : claim_block_deletion_prev ct ℓ v ≤ v :=
  Finset.sup_le fun w hw => (Finset.mem_filter.1 hw).2.le

theorem claim_block_deletion_endpts_le (ct : Ctx) (ℓ : ℝ) (v : ℕ) (hv : v ∈ ct.endpts ℓ) : v ≤ ct.A := by
  rw [← claim_block_deletion_endpts_sup ct ℓ]; exact Finset.le_sup (f := id) hv

/-- (PROVED) the restricted step leaves a block factor unchanged off the guard arc. -/
theorem claim_block_deletion_phi_shift (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (s : Sched ct.H N) (x : ℤ)
    (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (γ ℓ : ℝ) (p : (Fin N → Bool) × ℕ)
    (hv : p.2 ≤ ct.A) (z h : ℤ) (η : ℝ)
    (hh : dist1 ((claim_block_deletion_a ct s x M u t t' p.1 : ℝ) * (h : ℝ) / (ct.b : ℝ) ^ p.2) ≤ η)
    (hz : η * (ct.b : ℝ) ^ p.2 / (ct.b : ℝ) ^ claim_block_deletion_prev ct ℓ p.2 <
      dist1 (((claim_block_deletion_m ct s x M u t t' p.1 + claim_block_deletion_a ct s x M u t t' p.1 * z
        : ℤ) : ℝ) / (ct.b : ℝ) ^ claim_block_deletion_prev ct ℓ p.2)) :
    claim_block_deletion_phi ct s x M u t t' γ ℓ p (z + h) = claim_block_deletion_phi ct s x M u t t' γ ℓ p z := by
  unfold claim_block_deletion_phi
  have hQ : ((ct.Q : ℕ) : ℤ) = (ct.b : ℤ) ^ ct.A := by unfold Ctx.Q; push_cast; ring
  rw [hQ]
  have e : claim_block_deletion_m ct s x M u t t' p.1 + claim_block_deletion_a ct s x M u t t' p.1 * (z + h)
      = (claim_block_deletion_m ct s x M u t t' p.1 + claim_block_deletion_a ct s x M u t t' p.1 * z)
        + claim_block_deletion_a ct s x M u t t' p.1 * h := by ring
  rw [e, claim_block_deletion_blk_inv ct.b ct.A p.2 _ hb (claim_block_deletion_prev_le ct ℓ p.2) hv _ _ η
    (by push_cast; exact hh) hz]

/-- (PROVED) the bottom step (draws multiples of `b^{v0}`) leaves the bottom block invariant. -/
theorem claim_block_deletion_phi_shift0 (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (s : Sched ct.H N) (x : ℤ)
    (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (γ ℓ : ℝ) (p : (Fin N → Bool) × ℕ)
    (hv : p.2 ≤ ct.A) (z h : ℤ) (hdvd : (ct.b : ℤ) ^ p.2 ∣ h) :
    claim_block_deletion_phi ct s x M u t t' γ ℓ p (z + h) = claim_block_deletion_phi ct s x M u t t' γ ℓ p z := by
  unfold claim_block_deletion_phi
  have hQ : ((ct.Q : ℕ) : ℤ) = (ct.b : ℤ) ^ ct.A := by unfold Ctx.Q; push_cast; ring
  rw [hQ, claim_block_deletion_mod_mod ct.b ct.A p.2 hb hv, claim_block_deletion_mod_mod ct.b ct.A p.2 hb hv]
  obtain ⟨c, hc⟩ := hdvd
  have e : claim_block_deletion_m ct s x M u t t' p.1 + claim_block_deletion_a ct s x M u t t' p.1 * (z + h)
      = (claim_block_deletion_m ct s x M u t t' p.1 + claim_block_deletion_a ct s x M u t t' p.1 * z)
        + (ct.b : ℤ) ^ p.2 * (claim_block_deletion_a ct s x M u t t' p.1 * c) := by rw [hc]; ring
  rw [e, Int.add_mul_emod_self_left]

/-- (PROVED) arc count for an arithmetic progression from `erdos_turan_AP`: if `‖hξ‖ ≥ δ` for
`1 ≤ h ≤ H`, then `#{y < Y : ‖yξ + β‖ ≤ thr} ≤ 3 thr Y + 8Y/(H+1) + (1 + log H)/δ`. -/
theorem claim_block_deletion_arc_count (Y : ℕ) (ξ β thr : ℝ) (hthr0 : 0 < thr) (hthr : thr ≤ 1 / 4)
    (H : ℕ) (δ : ℝ) (hδ : 0 < δ) (htest : ∀ h : ℕ, 1 ≤ h → h ≤ H → δ ≤ dist1 ((h : ℝ) * ξ)) :
    (((Finset.range Y).filter (fun y : ℕ => dist1 ((y : ℝ) * ξ + β) ≤ thr)).card : ℝ)
      ≤ 3 * thr * Y + 8 * Y / (H + 1) + (1 + Real.log H) / δ := by
  have hET := DigitSums.ErdosTuran.erdos_turan_AP Y ξ β (-thr) (3 * thr) (by positivity)
    (by linarith) H (fun h hh => by
      have := htest h (Finset.mem_Icc.1 hh).1 (Finset.mem_Icc.1 hh).2
      intro h0; unfold dist1 at this; rw [h0, abs_zero] at this; linarith)
  have hcard : (((Finset.range Y).filter (fun y : ℕ => dist1 ((y : ℝ) * ξ + β) ≤ thr)).card : ℝ) ≤
      (DigitSums.ErdosTuran.rcount (fun t : Fin Y => (t : ℝ) * ξ + β) (-thr) (3 * thr) : ℝ) := by
    unfold DigitSums.ErdosTuran.rcount
    set B := Finset.univ.filter (fun t : Fin Y => Int.fract (((t : ℝ) * ξ + β) - -thr) < 3 * thr)
    have : ((Finset.range Y).filter (fun y : ℕ => dist1 ((y : ℝ) * ξ + β) ≤ thr)).card ≤
        (B.map Fin.valEmbedding).card := by
      refine Finset.card_le_card fun y hy => ?_
      obtain ⟨hyY, hyd⟩ := Finset.mem_filter.1 hy
      have hyY' := Finset.mem_range.1 hyY
      refine Finset.mem_map.2 ⟨⟨y, hyY'⟩, ?_, rfl⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      set x : ℝ := (y : ℝ) * ξ + β
      have hr : |x - round x| ≤ thr := hyd
      have hfr : Int.fract (x - -thr) = x - round x + thr := by
        rw [Int.fract_eq_iff]
        refine ⟨by linarith [neg_abs_le (x - round x)], by linarith [le_abs_self (x - round x)],
          round x, by ring⟩
      rw [hfr]; linarith [le_abs_self (x - round x)]
    rw [Finset.card_map] at this
    exact_mod_cast this
  have hsum : ∑ h ∈ Finset.Icc 1 H, 1 / ((h : ℝ) * |(h : ℝ) * ξ - round ((h : ℝ) * ξ)|)
      ≤ (1 + Real.log H) / δ := by
    calc _ ≤ ∑ h ∈ Finset.Icc 1 H, (1 / δ) * (1 / (h : ℝ)) := by
          refine Finset.sum_le_sum fun h hh => ?_
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hh
          have hp : (0 : ℝ) < h := by exact_mod_cast h1
          have := htest h h1 h2
          unfold dist1 at this
          have hpos : 0 < |(h : ℝ) * ξ - round ((h : ℝ) * ξ)| := lt_of_lt_of_le hδ this
          rw [one_div_mul_one_div, one_div_le_one_div (mul_pos hp hpos) (mul_pos hδ hp)]
          nlinarith
      _ = (1 / δ) * ∑ i ∈ Finset.range H, (1 : ℝ) / ((i : ℝ) + 1) := by
          rw [← Finset.mul_sum]
          congr 1
          have hI : Finset.Icc 1 H = (Finset.range H).image (· + 1) := by
            ext i; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨i - 1, by omega, by omega⟩
            · rintro ⟨a, ha, rfl⟩; omega
          rw [hI, Finset.sum_image (fun a _ b _ h => by simpa using h)]
          refine Finset.sum_congr rfl fun i _ => ?_
          push_cast; ring
      _ ≤ (1 / δ) * (1 + Real.log H) := mul_le_mul_of_nonneg_left (harm_real H) (by positivity)
      _ = _ := by ring
  have := (abs_le.1 hET).2
  linarith

/-- bookkeeping: for large `ν` the retained endpoint `B` is a block endpoint (`⌈.01 log_b Y⌉ ≤ B ≤ A`,
`ℓ'' ∣ B - v0` by the choice of `v0`). -/
theorem claim_block_deletion_Bmem (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∀ ℓ : ℝ, 0 < ℓ → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      (cts ν).v0 ℓ ≤ (cts ν).A ∧ (cts ν).B ∈ (cts ν).endpts ℓ)) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  refine ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 hη1 hη1' => ⟨1, one_pos, fun χ hχ hχ' => ?_⟩⟩⟩
  intro ν1 bands hbands ℓ hℓ
  refine ⟨50, fun ν hν => ?_⟩
  beta_reduce
  set ct : Ctx := ⟨b, P, ⟨m, E, a0, k, CP, η1, χ⟩, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hνr : (50 : ℝ) ≤ ν := by exact_mod_cast hν
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  -- `Y ≤ X`
  have hηH : ct.η ct.H ≤ 1 := by
    show χ ^ (2 * ct.H) * η1 ≤ 1
    have : χ ^ (2 * ct.H) ≤ 1 := pow_le_one₀ hχ.le hχ'.le
    nlinarith
  have hYX : (ct.Y : ℝ) ≤ X := by
    show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X
    have h0 : 0 ≤ ct.η ct.H := by show 0 ≤ χ ^ (2 * ct.H) * η1; positivity
    calc ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η ct.H := Nat.floor_le (by positivity)
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hηH
      _ = X := Real.rpow_one X
  have hlog : Real.logb b ct.Y ≤ ν := by
    rcases Nat.eq_zero_or_pos ct.Y with h0 | h0
    · rw [h0]; simp
    · have hYp : (0 : ℝ) < ct.Y := by exact_mod_cast h0
      calc Real.logb b ct.Y ≤ Real.logb b X := Real.logb_le_logb_of_le hb1 hYp hYX
        _ = ν := by rw [hX, Real.logb_pow, Real.logb_self_eq_one hb1, mul_one]
  set c : ℕ := ⌈(0.01 : ℝ) * Real.logb ct.b ct.Y⌉₊ with hc
  have hlog0 : 0 ≤ (0.01 : ℝ) * Real.logb ct.b ct.Y := by
    rcases Nat.eq_zero_or_pos ct.Y with h0 | h0
    · show 0 ≤ (0.01 : ℝ) * Real.logb b ct.Y; rw [h0]; simp
    · have : (1 : ℝ) ≤ ct.Y := by exact_mod_cast h0
      exact mul_nonneg (by norm_num) (Real.logb_nonneg hb1 this)
  have hcr : (c : ℝ) < 0.01 * ν + 1 := by
    have := Nat.ceil_lt_add_one hlog0
    have h2 : (0.01 : ℝ) * Real.logb ct.b ct.Y ≤ 0.01 * ν := by
      show (0.01 : ℝ) * Real.logb b ct.Y ≤ 0.01 * ν; linarith
    rw [hc]; linarith
  -- `c ≤ B ≤ A`
  have hB5 : ⌊(0.05 : ℝ) * ν⌋₊ ≤ ct.B := by
    show ⌊(0.05 : ℝ) * ν⌋₊ ≤ Bex ct.d ν
    unfold Bex; split_ifs
    · exact le_rfl
    · exact Nat.floor_le_floor (by nlinarith)
  have hcB : c ≤ ct.B := by
    have h1 : (0.05 : ℝ) * ν - 1 < ⌊(0.05 : ℝ) * ν⌋₊ := Nat.sub_one_lt_floor _
    have h2 : (c : ℝ) < ⌊(0.05 : ℝ) * ν⌋₊ := by linarith
    have h3 : c < ⌊(0.05 : ℝ) * ν⌋₊ := by exact_mod_cast h2
    omega
  have hBA : ct.B ≤ ct.A := by
    show Bex ct.d ν ≤ Aex ν
    unfold Bex Aex; split_ifs
    · exact Nat.floor_le_floor (by nlinarith)
    · exact Nat.floor_le_floor (by nlinarith)
  -- the residue
  set L' : ℕ := ct.lexp ℓ with hL'
  set r : ℤ := ((ct.B : ℤ) - c) % (L' : ℤ) with hr
  set q : ℤ := ((ct.B : ℤ) - c) / (L' : ℤ) with hq
  have hrq : r + L' * q = (ct.B : ℤ) - c := Int.emod_add_mul_ediv _ _
  have hBc : (0 : ℤ) ≤ (ct.B : ℤ) - c := by omega
  have hq0 : 0 ≤ q := Int.ediv_nonneg hBc (by positivity)
  have hr0 : 0 ≤ r := by
    rcases Nat.eq_zero_or_pos L' with h0 | h0
    · rw [hr, h0]; simp; omega
    · exact Int.emod_nonneg _ (by exact_mod_cast h0.ne')
  have hLq : (0 : ℤ) ≤ L' * q := by positivity
  have hv0 : ct.v0 ℓ = c + r.toNat := rfl
  have hrn : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have hv0B : ct.v0 ℓ ≤ ct.B := by rw [hv0]; omega
  have hdvd : L' ∣ ct.B - ct.v0 ℓ := by
    have : ((ct.B - ct.v0 ℓ : ℕ) : ℤ) = (L' : ℤ) * q := by
      rw [Nat.cast_sub hv0B, hv0]; push_cast; rw [hrn]; linarith
    have h2 : (L' : ℤ) ∣ ((ct.B - ct.v0 ℓ : ℕ) : ℤ) := ⟨q, this⟩
    exact_mod_cast h2
  refine ⟨le_trans hv0B hBA, ?_⟩
  unfold Ctx.endpts
  refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hv0B, hdvd⟩)

/-- bookkeeping: the number of block endpoints is bounded (`A ≤ ν`, `ℓ'' ≫ ν`). -/
theorem claim_block_deletion_Kbound (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∀ ℓ : ℝ, 0 < ℓ → ∃ E0 : ℕ, ∃ ν0 : ℕ,
      ∀ ν, ν0 ≤ ν → ((cts ν).endpts ℓ).card ≤ E0)) := by
  refine regime_mono b P (claim_L_growth b hb P hd) ?_
  intro pr h ν1 bands hbands ℓ hℓ
  obtain ⟨θ, hθ, ν0, H⟩ := h ν1 bands hbands ℓ hℓ
  refine ⟨⌈1 / θ⌉₊ + 2, max ν0 1, fun ν hν => ?_⟩
  have hν0 : ν0 ≤ ν := le_trans (le_max_left _ _) hν
  have hν1 : 1 ≤ ν := le_trans (le_max_right _ _) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hL := H ν hν0
  beta_reduce at hL ⊢
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  -- `ℓ'' ≥ θ ν`
  have hlex : θ * ν ≤ ct.lexp ℓ := by
    have : ((b : ℝ) ^ ν) ^ θ ≤ (b : ℝ) ^ ((ct.lexp ℓ : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; simpa [Ctx.L] using hL
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)] at this
    have := (Real.rpow_le_rpow_left_iff hb1).1 this
    linarith
  have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
  have hlex1 : 1 ≤ ct.lexp ℓ := by
    have : (0 : ℝ) < ct.lexp ℓ := lt_of_lt_of_le (by positivity) hlex
    exact_mod_cast this
  have hAν : ct.A ≤ ν := by
    unfold Ctx.A Aex
    apply Nat.floor_le_of_le
    nlinarith
  have hAq : ct.A / ct.lexp ℓ ≤ ⌈1 / θ⌉₊ := by
    apply Nat.div_le_of_le_mul
    have h1 : (ct.A : ℝ) ≤ ct.lexp ℓ * ⌈1 / θ⌉₊ := by
      have hA' : (ct.A : ℝ) ≤ ν := by exact_mod_cast hAν
      have hc : 1 / θ ≤ (⌈1 / θ⌉₊ : ℝ) := Nat.le_ceil _
      have : (ν : ℝ) ≤ ct.lexp ℓ * (1 / θ) := by
        rw [mul_one_div, le_div_iff₀ hθ]; linarith
      calc (ct.A : ℝ) ≤ ν := hA'
        _ ≤ ct.lexp ℓ * (1 / θ) := this
        _ ≤ ct.lexp ℓ * ⌈1 / θ⌉₊ := by gcongr
    exact_mod_cast h1
  unfold Ctx.endpts
  refine (Finset.card_insert_le _ _).trans ?_
  have hcard : ((Finset.range (ct.A + 1)).filter fun v =>
      ct.v0 ℓ ≤ v ∧ (ct.lexp ℓ ∣ v - ct.v0 ℓ)).card ≤ (Finset.range (ct.A / ct.lexp ℓ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun v => (v - ct.v0 ℓ) / ct.lexp ℓ) ?_ ?_
    · intro v hv
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hv
      simp only [Finset.coe_range, Set.mem_Iio]
      have : (v - ct.v0 ℓ) / ct.lexp ℓ ≤ ct.A / ct.lexp ℓ := Nat.div_le_div_right (by omega)
      omega
    · intro v hv w hw hvw
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hv hw
      have e1 := Nat.div_mul_cancel hv.2.2
      have e2 := Nat.div_mul_cancel hw.2.2
      simp only at hvw
      rw [hvw] at e1
      omega
  rw [Finset.card_range] at hcard
  omega

/-- bookkeeping (PROVED): `L ≥ X^θ`, `Y ≥ X^θ`, `L ≤ Y` (for `ℓ ≤ 1`), `ℓ'' ≥ 1`. -/
theorem claim_block_deletion_LY (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∃ θ : ℝ, 0 < θ ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ((b : ℝ) ^ ν) ^ θ ≤ ((cts ν).L ℓ : ℝ) ∧
        ((b : ℝ) ^ ν) ^ θ ≤ ((cts ν).Y : ℝ) ∧ ((cts ν).L ℓ : ℝ) ≤ (cts ν).Y ∧ 1 ≤ (cts ν).lexp ℓ)) := by
  refine regime_mono b P (claim_L_growth b hb P hd) ?_
  intro pr h ν1 bands hbands ℓ hℓ hℓ1
  obtain ⟨θ1, hθ1, ν2, H1⟩ := h ν1 bands hbands ℓ hℓ
  obtain ⟨θ2, hθ2, ν3, H2⟩ := h ν1 bands hbands 1 one_pos
  refine ⟨min θ1 θ2, lt_min hθ1 hθ2, max (max ν2 ν3) 1, fun ν hν => ?_⟩
  have hν2 : ν2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν3 : ν3 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν1 : 1 ≤ ν := le_trans (le_max_right _ _) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 < X := one_lt_pow₀ hb1 (by omega)
  have hL1 := H1 ν hν2
  have hL2 := H2 ν hν3
  beta_reduce at hL1 hL2 ⊢
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hXθ1 : 1 < X ^ θ2 := Real.one_lt_rpow hX1 hθ2
  have hY1 : 1 ≤ ct.Y := by
    by_contra hY
    have hY0 : ct.Y = 0 := by omega
    have : (ct.L 1 : ℝ) = 1 := by simp [Ctx.L, Ctx.lexp, hY0]
    rw [this] at hL2; linarith
  have hYr : (1 : ℝ) ≤ ct.Y := by exact_mod_cast hY1
  have hlog : 0 ≤ Real.logb b ct.Y := Real.logb_nonneg hb1 hYr
  have hLle : ∀ ℓ' : ℝ, 0 ≤ ℓ' → ℓ' ≤ 1 → (ct.L ℓ' : ℝ) ≤ ct.Y := by
    intro ℓ' h0 h1
    unfold Ctx.L Ctx.lexp
    push_cast
    rw [← Real.rpow_natCast]
    calc (b : ℝ) ^ ((⌊ℓ' * Real.logb (ct.b : ℝ) ct.Y⌋₊ : ℕ) : ℝ)
        ≤ (b : ℝ) ^ (Real.logb b ct.Y) := by
          refine Real.rpow_le_rpow_of_exponent_le hb1.le ?_
          refine (Nat.floor_le (by positivity)).trans ?_
          show ℓ' * Real.logb b ct.Y ≤ Real.logb b ct.Y
          nlinarith
      _ = ct.Y := Real.rpow_logb (by linarith) hb1.ne' (by linarith)
  have hθX : ∀ θ, min θ1 θ2 ≤ θ → X ^ min θ1 θ2 ≤ X ^ θ := fun θ h =>
    Real.rpow_le_rpow_of_exponent_le hX1.le h
  refine ⟨(hθX θ1 (min_le_left _ _)).trans hL1, (hθX θ2 (min_le_right _ _)).trans
    (hL2.trans (hLle 1 zero_le_one le_rfl)), hLle ℓ hℓ.le hℓ1, ?_⟩
  by_contra h0
  have h00 : ct.lexp ℓ = 0 := by omega
  have : (ct.L ℓ : ℝ) = 1 := by simp [Ctx.L, h00]
  rw [this] at hL1
  have := Real.one_lt_rpow hX1 hθ1
  linarith

/-- bookkeeping (PROVED, deterministic): with `ℓ'' ≥ 1` and `v0 ≤ A`, every block endpoint `v ≠ v0`
has its predecessor among the endpoints, at distance at most `ℓ''`. -/
theorem claim_block_deletion_prev_struct (ct : Ctx) (ℓ : ℝ) (hl : 1 ≤ ct.lexp ℓ)
    (hv0 : ct.v0 ℓ ≤ ct.A) (v : ℕ) (hv : v ∈ ct.endpts ℓ) (hne : v ≠ ct.v0 ℓ) :
    claim_block_deletion_prev ct ℓ v ∈ ct.endpts ℓ ∧ v ≤ claim_block_deletion_prev ct ℓ v + ct.lexp ℓ := by
  set l := ct.lexp ℓ
  set v0 := ct.v0 ℓ
  -- an endpoint `w < v` with `v ≤ w + l`
  obtain ⟨w, hwE, hwv, hvw⟩ : ∃ w ∈ ct.endpts ℓ, w < v ∧ v ≤ w + l := by
    have hfilt : ∀ u, u ∈ (Finset.range (ct.A + 1)).filter (fun u => v0 ≤ u ∧ (l ∣ u - v0)) →
        u ∈ ct.endpts ℓ := fun u hu => Finset.mem_insert_of_mem hu
    by_cases hvF : v ∈ (Finset.range (ct.A + 1)).filter (fun u => v0 ≤ u ∧ (l ∣ u - v0))
    · obtain ⟨hvr, hv0v, hdv⟩ := Finset.mem_filter.1 hvF
      have hlt : v0 < v := lt_of_le_of_ne hv0v (Ne.symm hne)
      obtain ⟨q, hq⟩ := hdv
      have hq1 : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with h | h
        · rw [h] at hq; omega
        · exact h
      refine ⟨v - l, hfilt _ (Finset.mem_filter.2 ⟨by simp at hvr ⊢; omega, ?_, ?_⟩), by omega, by omega⟩
      · have : l ≤ v - v0 := by rw [hq]; exact Nat.le_mul_of_pos_right l hq1
        omega
      · refine ⟨q - 1, ?_⟩
        have : l ≤ v - v0 := by rw [hq]; exact Nat.le_mul_of_pos_right l hq1
        rw [Nat.mul_sub_one]; omega
    · have hvA : v = ct.A := by
        unfold Ctx.endpts at hv
        rcases Finset.mem_insert.1 hv with h | h
        · exact h
        · exact absurd h hvF
      obtain ⟨q, hqdef⟩ : ∃ q, q = (ct.A - v0) / l := ⟨_, rfl⟩
      have h2 := Nat.mod_add_div (ct.A - v0) l
      have h3 := Nat.mod_lt (ct.A - v0) (by omega : 0 < l)
      rw [← hqdef] at h2
      have hw : v0 + l * q ≤ ct.A := by omega
      have hmod : ct.A - (v0 + l * q) < l := by omega
      have hwF : v0 + l * q ∈ (Finset.range (ct.A + 1)).filter (fun u => v0 ≤ u ∧ (l ∣ u - v0)) :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega, ⟨q, by omega⟩⟩
      have hwne : v0 + l * q ≠ v := fun h => hvF (h ▸ hwF)
      refine ⟨v0 + l * q, hfilt _ hwF, by omega, by omega⟩
  have hne' : ((ct.endpts ℓ).filter (· < v)).Nonempty := ⟨w, Finset.mem_filter.2 ⟨hwE, hwv⟩⟩
  obtain ⟨u, hu, hsup⟩ := Finset.exists_mem_eq_sup _ hne' id
  have hwle : w ≤ claim_block_deletion_prev ct ℓ v :=
    Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hwE, hwv⟩)
  refine ⟨?_, by omega⟩
  unfold claim_block_deletion_prev
  rw [hsup]
  exact (Finset.mem_filter.1 hu).1

/-- bookkeeping (PROVED): scale facts for large `ν` (`η_H ≤ 1`): `⌈.01 log_b Y⌉ < .01ν + 1`,
`ℓ'' ≤ ℓν`, `.05ν - 1 < B ≤ A`. -/
theorem claim_block_deletion_scales (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∀ ℓ : ℝ, 0 < ℓ → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ((⌈(0.01 : ℝ) * Real.logb (cts ν).b (cts ν).Y⌉₊ : ℕ) : ℝ) < 0.01 * ν + 1 ∧
      ((cts ν).lexp ℓ : ℝ) ≤ ℓ * ν ∧ (0.05 : ℝ) * ν - 1 < (cts ν).B ∧ (cts ν).B ≤ (cts ν).A)) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  refine ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 hη1 hη1' => ⟨1, one_pos, fun χ hχ hχ' => ?_⟩⟩⟩
  intro ν1 bands hbands ℓ hℓ
  refine ⟨1, fun ν hν => ?_⟩
  beta_reduce
  set ct : Ctx := ⟨b, P, ⟨m, E, a0, k, CP, η1, χ⟩, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hηH : ct.η ct.H ≤ 1 := by
    show χ ^ (2 * ct.H) * η1 ≤ 1
    have : χ ^ (2 * ct.H) ≤ 1 := pow_le_one₀ hχ.le hχ'.le
    nlinarith
  have hYX : (ct.Y : ℝ) ≤ X := by
    show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X
    have h0 : 0 ≤ ct.η ct.H := by show 0 ≤ χ ^ (2 * ct.H) * η1; positivity
    calc ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η ct.H := Nat.floor_le (by positivity)
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hηH
      _ = X := Real.rpow_one X
  have hlog : Real.logb b ct.Y ≤ ν := by
    rcases Nat.eq_zero_or_pos ct.Y with h0 | h0
    · rw [h0]; simp
    · have hYp : (0 : ℝ) < ct.Y := by exact_mod_cast h0
      calc Real.logb b ct.Y ≤ Real.logb b X := Real.logb_le_logb_of_le hb1 hYp hYX
        _ = ν := by rw [hX, Real.logb_pow, Real.logb_self_eq_one hb1, mul_one]
  have hlog0 : 0 ≤ Real.logb b ct.Y := by
    rcases Nat.eq_zero_or_pos ct.Y with h0 | h0
    · rw [h0]; simp
    · exact Real.logb_nonneg hb1 (by exact_mod_cast h0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 0.01 * Real.logb ct.b ct.Y by
      show (0 : ℝ) ≤ 0.01 * Real.logb b ct.Y; positivity)
    have h2 : (0.01 : ℝ) * Real.logb ct.b ct.Y ≤ 0.01 * ν := by
      show (0.01 : ℝ) * Real.logb b ct.Y ≤ 0.01 * ν; linarith
    linarith
  · show ((⌊ℓ * Real.logb b ct.Y⌋₊ : ℕ) : ℝ) ≤ ℓ * ν
    exact (Nat.floor_le (by positivity)).trans (by nlinarith)
  · have h1 : (0.05 : ℝ) * ν - 1 < ⌊(0.05 : ℝ) * ν⌋₊ := Nat.sub_one_lt_floor _
    have hB5 : ⌊(0.05 : ℝ) * ν⌋₊ ≤ ct.B := by
      show ⌊(0.05 : ℝ) * ν⌋₊ ≤ Bex ct.d ν
      unfold Bex; split_ifs
      · exact le_rfl
      · exact Nat.floor_le_floor (by nlinarith)
    have : ((⌊(0.05 : ℝ) * ν⌋₊ : ℕ) : ℝ) ≤ ct.B := by exact_mod_cast hB5
    linarith
  · show Bex ct.d ν ≤ Aex ν
    unfold Bex Aex; split_ifs
    · exact Nat.floor_le_floor (by nlinarith)
    · exact Nat.floor_le_floor (by nlinarith)

/-- (PROVED, deterministic) if `⌈.01 log_b Y⌉ + ℓ'' < B ≤ A` and `ℓ'' ≥ 1`, then `B` is an endpoint
and its predecessor is `B - ℓ''`. -/
theorem claim_block_deletion_prev_B (ct : Ctx) (ℓ : ℝ) (hl : 1 ≤ ct.lexp ℓ)
    (hcB : ⌈(0.01 : ℝ) * Real.logb ct.b ct.Y⌉₊ + ct.lexp ℓ < ct.B) (hBA : ct.B ≤ ct.A) :
    ct.lexp ℓ ≤ ct.B ∧ claim_block_deletion_prev ct ℓ ct.B = ct.B - ct.lexp ℓ ∧
      ct.B ∈ ct.endpts ℓ ∧ ct.v0 ℓ ≤ ct.B ∧ ct.lexp ℓ ∣ ct.B - ct.v0 ℓ := by
  set L' : ℕ := ct.lexp ℓ with hL'
  set c : ℕ := ⌈(0.01 : ℝ) * Real.logb ct.b ct.Y⌉₊ with hc
  set r : ℤ := ((ct.B : ℤ) - c) % (L' : ℤ) with hr
  set q : ℤ := ((ct.B : ℤ) - c) / (L' : ℤ) with hq
  have hrq : r + L' * q = (ct.B : ℤ) - c := Int.emod_add_mul_ediv _ _
  have hL0 : (0 : ℤ) < L' := by exact_mod_cast hl
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hL0.ne'
  have hr1 : r < L' := Int.emod_lt_of_pos _ hL0
  have hv0 : ct.v0 ℓ = c + r.toNat := rfl
  have hrn : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have hv0B : ct.v0 ℓ < ct.B := by rw [hv0]; omega
  -- `B - v0 = L' q`
  have hBv : ((ct.B - ct.v0 ℓ : ℕ) : ℤ) = (L' : ℤ) * q := by
    rw [Nat.cast_sub hv0B.le, hv0]; push_cast; rw [hrn]; linarith
  have hdvd : L' ∣ ct.B - ct.v0 ℓ := by
    have h2 : (L' : ℤ) ∣ ((ct.B - ct.v0 ℓ : ℕ) : ℤ) := ⟨q, hBv⟩
    exact_mod_cast h2
  have hLB : L' ≤ ct.B - ct.v0 ℓ := Nat.le_of_dvd (by omega) hdvd
  have hmemF : ∀ u, u ≤ ct.A → ct.v0 ℓ ≤ u → L' ∣ u - ct.v0 ℓ → u ∈ ct.endpts ℓ := fun u h1 h2 h3 =>
    Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h2, h3⟩)
  have hBmem : ct.B ∈ ct.endpts ℓ := hmemF _ hBA hv0B.le hdvd
  have hBl : ct.B - L' ∈ ct.endpts ℓ := hmemF _ (by omega) (by omega) (by
    have : ct.B - L' - ct.v0 ℓ = (ct.B - ct.v0 ℓ) - L' := by omega
    rw [this]; exact Nat.dvd_sub hdvd (dvd_refl _))
  refine ⟨by omega, ?_, hBmem, hv0B.le, hdvd⟩
  apply le_antisymm
  · refine Finset.sup_le fun u hu => ?_
    obtain ⟨huE, huB⟩ := Finset.mem_filter.1 hu
    show u ≤ ct.B - L'
    unfold Ctx.endpts at huE
    rcases Finset.mem_insert.1 huE with h | h
    · omega
    · obtain ⟨_, hvu, hdu⟩ := Finset.mem_filter.1 h
      by_contra hlt
      push_neg at hlt
      have hd2 : L' ∣ (ct.B - ct.v0 ℓ) - (u - ct.v0 ℓ) := Nat.dvd_sub hdvd hdu
      have : (ct.B - ct.v0 ℓ) - (u - ct.v0 ℓ) = ct.B - u := by omega
      rw [this] at hd2
      have := Nat.le_of_dvd (by omega) hd2
      omega
  · exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hBl, by omega⟩)

theorem claim_block_deletion_floor_div (r : ℤ) (w : ℕ) (hw : 0 < w) :
    ⌊(r : ℝ) / (w : ℝ)⌋ = r / (w : ℤ) := by
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hN := Int.emod_add_mul_ediv r (w : ℤ)
  have h0 : 0 ≤ r % (w : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hw.ne')
  have h1 : r % (w : ℤ) < w := Int.emod_lt_of_pos _ (by exact_mod_cast hw)
  have h0r : (0 : ℝ) ≤ ((r % (w : ℤ) : ℤ) : ℝ) := by exact_mod_cast h0
  have h1r : ((r % (w : ℤ) : ℤ) : ℝ) < w := by exact_mod_cast h1
  have hNr : (r : ℝ) = ((r % (w : ℤ) : ℤ) : ℝ) + (w : ℝ) * ((r / (w : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast hN.symm
  have e : (r : ℝ) / w = ((r / (w : ℤ) : ℤ) : ℝ) + ((r % (w : ℤ) : ℤ) : ℝ) / w := by
    rw [hNr]; field_simp; ring
  rw [Int.floor_eq_iff, e]
  constructor
  · have : 0 ≤ ((r % (w : ℤ) : ℤ) : ℝ) / w := by positivity
    linarith
  · have : ((r % (w : ℤ) : ℤ) : ℝ) / w < 1 := by rw [div_lt_one hwr]; exact h1r
    linarith

/-- (PROVED) the retained block read on the circle: `g(z) = gU((⌊P(z_0)/Q⌋ + a_0 z)/U)`, `U = b^B`,
when its lower edge is `B - ℓ''`. -/
theorem claim_block_deletion_g_eq (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (s : Sched ct.H N) (x : ℤ)
    (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (γ ℓ : ℝ) (hlB : ct.lexp ℓ ≤ ct.B)
    (hBA : ct.B ≤ ct.A) (hprevB : claim_block_deletion_prev ct ℓ ct.B = ct.B - ct.lexp ℓ) (z : ℤ) :
    claim_block_deletion_g ct s x M u t t' γ ℓ z =
      claim_block_deletion_gU ct.b γ (ct.lexp ℓ)
        (((claim_block_deletion_m ct s x M u t t' (fun _ => false) : ℝ)
          + (claim_block_deletion_a ct s x M u t t' (fun _ => false) : ℝ) * z) / (ct.b : ℝ) ^ ct.B) := by
  unfold claim_block_deletion_g claim_block_deletion_phi claim_block_deletion_gU
  have hcp : ∀ w : ℂ, cpow (fun _ : Fin N => false) w = w := fun w => by unfold cpow; simp
  simp only [hcp]
  set Nz : ℤ := claim_block_deletion_m ct s x M u t t' (fun _ => false)
    + claim_block_deletion_a ct s x M u t t' (fun _ => false) * z with hNz
  have hNr : ((claim_block_deletion_m ct s x M u t t' (fun _ => false) : ℝ)
      + (claim_block_deletion_a ct s x M u t t' (fun _ => false) : ℝ) * z) = (Nz : ℝ) := by
    rw [hNz]; push_cast; ring
  rw [hNr]
  have hQ : ((ct.Q : ℕ) : ℤ) = (ct.b : ℤ) ^ ct.A := by unfold Ctx.Q; push_cast; ring
  congr 3
  unfold Spec.sb
  congr 2
  rw [hQ, claim_block_deletion_mod_mod ct.b ct.A ct.B hb hBA, hprevB]
  set pv := ct.B - ct.lexp ℓ with hpv
  have hbB : (0 : ℤ) < (ct.b : ℤ) ^ ct.B := by positivity
  have h0 : 0 ≤ Nz % ((ct.b : ℤ) ^ ct.B) := Int.emod_nonneg _ hbB.ne'
  have hw : 0 < ct.b ^ pv := pow_pos (by omega) _
  -- the fractional part
  have hfr : Int.fract ((Nz : ℝ) / (ct.b : ℝ) ^ ct.B)
      = ((Nz % ((ct.b ^ ct.B : ℕ) : ℤ) : ℤ) : ℝ) / ((ct.b ^ ct.B : ℕ) : ℝ) := by
    have := Int.fract_div_intCast_eq_div_intCast_mod (k := ℝ) (m := Nz) (n := ct.b ^ ct.B)
    push_cast at this ⊢; exact this
  have hsplit : ((ct.b ^ ct.B : ℕ) : ℝ) = (ct.b : ℝ) ^ ct.lexp ℓ * ((ct.b ^ pv : ℕ) : ℝ) := by
    push_cast; rw [← pow_add]; congr 1; omega
  have hval : (ct.b : ℝ) ^ ct.lexp ℓ * Int.fract ((Nz : ℝ) / (ct.b : ℝ) ^ ct.B)
      = ((Nz % ((ct.b : ℤ) ^ ct.B) : ℤ) : ℝ) / ((ct.b ^ pv : ℕ) : ℝ) := by
    rw [hfr, hsplit]
    have : (0 : ℝ) < (ct.b : ℝ) ^ ct.lexp ℓ := by positivity
    have : (0 : ℝ) < ((ct.b ^ pv : ℕ) : ℝ) := by exact_mod_cast hw
    push_cast; field_simp
  rw [hval, claim_block_deletion_floor_div _ _ hw]
  have : (((Nz % ((ct.b : ℤ) ^ ct.B)).toNat / ct.b ^ pv : ℕ) : ℤ)
      = (((Nz % ((ct.b : ℤ) ^ ct.B)) / ((ct.b ^ pv : ℕ) : ℤ)).toNat : ℤ) := by
    rw [Int.natCast_div, Int.toNat_of_nonneg h0,
      Int.toNat_of_nonneg (Int.ediv_nonneg h0 (by positivity))]
  exact_mod_cast this

/-- the cube of the circle step function `gU` is constant on the grid cell `[w/L², (w+1)/L²)`. -/
def claim_block_deletion_cellGood (b : ℕ) (γ : ℝ) (Lx K : ℕ) (α : Fin K → ℝ) (w : ℕ) : Prop :=
  ∀ θ : ℝ, (w : ℝ) / ((b ^ Lx : ℕ) : ℝ) ^ 2 ≤ θ → θ < ((w : ℝ) + 1) / ((b ^ Lx : ℕ) : ℝ) ^ 2 →
    claim_block_deletion_cube K α (claim_block_deletion_gU b γ Lx) θ =
      claim_block_deletion_cube K α (claim_block_deletion_gU b γ Lx) ((w : ℝ) / ((b ^ Lx : ℕ) : ℝ) ^ 2)

theorem claim_block_deletion_floor_stable (L : ℕ) (hL : 1 ≤ L) (z0 z z1 : ℝ) (h0 : z0 ≤ z)
    (h1 : z < z1) (hno : ¬ ∃ j : ℤ, (L : ℝ) * z0 < j ∧ (j : ℝ) < (L : ℝ) * z1) :
    ⌊(L : ℝ) * Int.fract z⌋ = ⌊(L : ℝ) * Int.fract z0⌋ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hfl1 : ⌊z⌋ = ⌊z0⌋ := by
    apply le_antisymm _ (Int.floor_le_floor h0)
    by_contra hlt
    push_neg at hlt
    apply hno
    refine ⟨L * ⌊z⌋, ?_, ?_⟩
    · have := Int.lt_floor_add_one z0
      have h3 : ((⌊z0⌋ + 1 : ℤ) : ℝ) ≤ ⌊z⌋ := by exact_mod_cast hlt
      push_cast at h3
      have : z0 < ⌊z⌋ := by linarith
      push_cast; nlinarith
    · have : (⌊z⌋ : ℝ) ≤ z := Int.floor_le z
      push_cast; nlinarith
  have hfl2 : ⌊(L : ℝ) * z⌋ = ⌊(L : ℝ) * z0⌋ := by
    apply le_antisymm _ (Int.floor_le_floor (mul_le_mul_of_nonneg_left h0 hL0.le))
    by_contra hlt
    push_neg at hlt
    apply hno
    refine ⟨⌊(L : ℝ) * z⌋, ?_, ?_⟩
    · have := Int.lt_floor_add_one ((L : ℝ) * z0)
      have h3 : ((⌊(L : ℝ) * z0⌋ + 1 : ℤ) : ℝ) ≤ ⌊(L : ℝ) * z⌋ := by exact_mod_cast hlt
      push_cast at h3; linarith
    · have := Int.floor_le ((L : ℝ) * z)
      have : (L : ℝ) * z < (L : ℝ) * z1 := mul_lt_mul_of_pos_left h1 hL0
      linarith
  have key : ∀ u : ℝ, ⌊(L : ℝ) * Int.fract u⌋ = ⌊(L : ℝ) * u⌋ - L * ⌊u⌋ := by
    intro u
    rw [Int.fract, mul_sub, show (L : ℝ) * (⌊u⌋ : ℝ) = (((L : ℤ) * ⌊u⌋ : ℤ) : ℝ) by push_cast; ring,
      Int.floor_sub_intCast]
  rw [key, key, hfl1, hfl2]

open scoped Classical in
theorem claim_block_deletion_jump_card (L : ℕ) (hL : 1 ≤ L) (a : ℝ) :
    ((Finset.range (L ^ 2)).filter (fun w : ℕ => ∃ j : ℤ, (L : ℝ) * ((w : ℝ) / (L : ℝ) ^ 2 + a) < j ∧
      (j : ℝ) < (L : ℝ) * (((w : ℝ) + 1) / (L : ℝ) ^ 2 + a))).card ≤ L := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hQ0 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hlow : ∀ w : ℕ, ⌊(L : ℝ) * a⌋ ≤ ⌊(L : ℝ) * ((w : ℝ) / (L : ℝ) ^ 2 + a)⌋ := by
    intro w
    apply Int.floor_le_floor
    have : 0 ≤ (w : ℝ) / (L : ℝ) ^ 2 := by positivity
    nlinarith
  have hfj : ∀ (v : ℕ) (i : ℤ), (L : ℝ) * ((v : ℝ) / (L : ℝ) ^ 2 + a) < i →
      ⌊(L : ℝ) * ((v : ℝ) / (L : ℝ) ^ 2 + a)⌋ < i := by
    intro v i hi
    have := Int.floor_le ((L : ℝ) * ((v : ℝ) / (L : ℝ) ^ 2 + a))
    exact_mod_cast (show ((⌊(L : ℝ) * ((v : ℝ) / (L : ℝ) ^ 2 + a)⌋ : ℤ) : ℝ) < i by linarith)
  have hmaps : ∀ w ∈ (Finset.range (L ^ 2)).filter (fun w : ℕ => ∃ j : ℤ,
      (L : ℝ) * ((w : ℝ) / (L : ℝ) ^ 2 + a) < j ∧ (j : ℝ) < (L : ℝ) * (((w : ℝ) + 1) / (L : ℝ) ^ 2 + a)),
      (⌊(L : ℝ) * ((w : ℝ) / (L : ℝ) ^ 2 + a)⌋ - ⌊(L : ℝ) * a⌋).toNat ∈ Finset.range L := by
    intro w hw
    obtain ⟨hwr, j, hj1, hj2⟩ := Finset.mem_filter.1 hw
    have hwL : (w : ℝ) + 1 ≤ (L : ℝ) ^ 2 := by
      have := Finset.mem_range.1 hwr; exact_mod_cast this
    have hz1le : (L : ℝ) * (((w : ℝ) + 1) / (L : ℝ) ^ 2 + a) ≤ L + L * a := by
      have : ((w : ℝ) + 1) / (L : ℝ) ^ 2 ≤ 1 := by rw [div_le_one hQ0]; exact hwL
      nlinarith
    have h5 := hfj w j hj1
    have hfa := Int.lt_floor_add_one ((L : ℝ) * a)
    have h1 : ⌊(L : ℝ) * ((w : ℝ) / (L : ℝ) ^ 2 + a)⌋ - ⌊(L : ℝ) * a⌋ < L := by
      have h2 : ((⌊(L : ℝ) * ((w : ℝ) / (L : ℝ) ^ 2 + a)⌋ + 1 : ℤ) : ℝ) ≤ j := by exact_mod_cast h5
      push_cast at h2
      have : ((⌊(L : ℝ) * ((w : ℝ) / (L : ℝ) ^ 2 + a)⌋ - ⌊(L : ℝ) * a⌋ : ℤ) : ℝ) < L := by
        push_cast; linarith
      exact_mod_cast this
    have h0 := hlow w
    rw [Finset.mem_range]; omega
  have hinj : Set.InjOn (fun w : ℕ => (⌊(L : ℝ) * ((w : ℝ) / (L : ℝ) ^ 2 + a)⌋ - ⌊(L : ℝ) * a⌋).toNat)
      ((Finset.range (L ^ 2)).filter (fun w : ℕ => ∃ j : ℤ, (L : ℝ) * ((w : ℝ) / (L : ℝ) ^ 2 + a) < j ∧
        (j : ℝ) < (L : ℝ) * (((w : ℝ) + 1) / (L : ℝ) ^ 2 + a))) := by
    intro w hw w' hw' heq
    simp only at heq
    obtain ⟨_, j, hj1, hj2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hw)
    obtain ⟨_, j', hj1', hj2'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hw')
    have h0 := hlow w
    have h0' := hlow w'
    have hfeq : ⌊(L : ℝ) * ((w : ℝ) / (L : ℝ) ^ 2 + a)⌋ = ⌊(L : ℝ) * ((w' : ℝ) / (L : ℝ) ^ 2 + a)⌋ := by
      omega
    have sep : ∀ v v' : ℕ, v < v' → ∀ i : ℤ, (L : ℝ) * ((v : ℝ) / (L : ℝ) ^ 2 + a) < i →
        (i : ℝ) < (L : ℝ) * (((v : ℝ) + 1) / (L : ℝ) ^ 2 + a) →
        ⌊(L : ℝ) * ((v : ℝ) / (L : ℝ) ^ 2 + a)⌋ < ⌊(L : ℝ) * ((v' : ℝ) / (L : ℝ) ^ 2 + a)⌋ := by
      intro v v' hvv' i hi1 hi2
      have hvr : (v : ℝ) + 1 ≤ v' := by exact_mod_cast hvv'
      have hz : ((v : ℝ) + 1) / (L : ℝ) ^ 2 ≤ (v' : ℝ) / (L : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hvr hQ0.le
      have hi3 : (i : ℝ) ≤ (L : ℝ) * ((v' : ℝ) / (L : ℝ) ^ 2 + a) := by nlinarith
      have h4 : i ≤ ⌊(L : ℝ) * ((v' : ℝ) / (L : ℝ) ^ 2 + a)⌋ := Int.le_floor.2 hi3
      have h5 := hfj v i hi1
      omega
    rcases lt_trichotomy w w' with hlt | heq' | hgt
    · exact absurd hfeq (ne_of_lt (sep w w' hlt j hj1 hj2))
    · exact heq'
    · exact absurd hfeq.symm (ne_of_lt (sep w' w hgt j' hj1' hj2'))
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rwa [Finset.card_range] at this

open scoped Classical in
/-- (c-core count) PROVED, combinatorial: at most `2^K L` of the `L²` grid cells contain a jump of the
cube (each of the `2^K` factors `gU(θ + α_S)` jumps at the `L` points `θ ∈ (L⁻¹ℤ - α_S) mod 1`, and a
cell of width `1/L²` contains at most one of them; a cell free of jumps is good). -/
theorem claim_block_deletion_badcells (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K : ℕ) (α : Fin K → ℝ) :
    (((Finset.range ((b ^ Lx) ^ 2)).filter
      (fun w => ¬ claim_block_deletion_cellGood b γ Lx K α w)).card : ℝ) ≤ 2 ^ K * ((b ^ Lx : ℕ) : ℝ) := by
  have hL1 : 1 ≤ b ^ Lx := Nat.one_le_pow _ _ (by omega)
  have hsub : (Finset.range ((b ^ Lx) ^ 2)).filter (fun w => ¬ claim_block_deletion_cellGood b γ Lx K α w)
      ⊆ (Finset.univ : Finset (Fin K → Bool)).biUnion (fun S =>
        (Finset.range ((b ^ Lx) ^ 2)).filter (fun w : ℕ => ∃ j : ℤ,
          ((b ^ Lx : ℕ) : ℝ) * ((w : ℝ) / ((b ^ Lx : ℕ) : ℝ) ^ 2 + ∑ i, if S i then α i else 0) < j ∧
          (j : ℝ) < ((b ^ Lx : ℕ) : ℝ) * (((w : ℝ) + 1) / ((b ^ Lx : ℕ) : ℝ) ^ 2
            + ∑ i, if S i then α i else 0))) := by
    intro w hw
    obtain ⟨hwr, hng⟩ := Finset.mem_filter.1 hw
    by_contra hnot
    apply hng
    intro θ h1 h2
    rw [claim_block_deletion_cube_closed, claim_block_deletion_cube_closed]
    refine Finset.prod_congr rfl fun S _ => ?_
    have hno : ¬ ∃ j : ℤ,
        ((b ^ Lx : ℕ) : ℝ) * ((w : ℝ) / ((b ^ Lx : ℕ) : ℝ) ^ 2 + ∑ i, if S i then α i else 0) < j ∧
        (j : ℝ) < ((b ^ Lx : ℕ) : ℝ) * (((w : ℝ) + 1) / ((b ^ Lx : ℕ) : ℝ) ^ 2
          + ∑ i, if S i then α i else 0) := fun hS =>
      hnot (Finset.mem_biUnion.2 ⟨S, Finset.mem_univ _, Finset.mem_filter.2 ⟨hwr, hS⟩⟩)
    have hfs := claim_block_deletion_floor_stable (b ^ Lx) hL1 _ (θ + ∑ i, if S i then α i else 0) _
      (by linarith) (by linarith) hno
    have hbL : (b : ℝ) ^ Lx = ((b ^ Lx : ℕ) : ℝ) := by push_cast; ring
    unfold claim_block_deletion_gU
    rw [hbL, hfs]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin K → Bool))) (t := fun S =>
        (Finset.range ((b ^ Lx) ^ 2)).filter (fun w : ℕ => ∃ j : ℤ,
          ((b ^ Lx : ℕ) : ℝ) * ((w : ℝ) / ((b ^ Lx : ℕ) : ℝ) ^ 2 + ∑ i, if S i then α i else 0) < j ∧
          (j : ℝ) < ((b ^ Lx : ℕ) : ℝ) * (((w : ℝ) + 1) / ((b ^ Lx : ℕ) : ℝ) ^ 2
            + ∑ i, if S i then α i else 0)))
  have h3 : ∑ S : Fin K → Bool, ((Finset.range ((b ^ Lx) ^ 2)).filter (fun w : ℕ => ∃ j : ℤ,
          ((b ^ Lx : ℕ) : ℝ) * ((w : ℝ) / ((b ^ Lx : ℕ) : ℝ) ^ 2 + ∑ i, if S i then α i else 0) < j ∧
          (j : ℝ) < ((b ^ Lx : ℕ) : ℝ) * (((w : ℝ) + 1) / ((b ^ Lx : ℕ) : ℝ) ^ 2
            + ∑ i, if S i then α i else 0))).card ≤ 2 ^ K * b ^ Lx := by
    calc _ ≤ ∑ _S : Fin K → Bool, b ^ Lx :=
          Finset.sum_le_sum fun S _ => claim_block_deletion_jump_card (b ^ Lx) hL1 _
      _ = 2 ^ K * b ^ Lx := by simp [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  have : ((Finset.range ((b ^ Lx) ^ 2)).filter
      (fun w => ¬ claim_block_deletion_cellGood b γ Lx K α w)).card ≤ 2 ^ K * b ^ Lx := by omega
  exact_mod_cast this

theorem claim_block_deletion_G_int (b : ℕ) (γ : ℝ) (Lx K : ℕ) (α : Fin K → ℝ) (x : ℝ) (n : ℤ) :
    claim_block_deletion_cube K α (claim_block_deletion_gU b γ Lx) (x + n) =
      claim_block_deletion_cube K α (claim_block_deletion_gU b γ Lx) x := by
  rw [claim_block_deletion_cube_closed, claim_block_deletion_cube_closed]
  refine Finset.prod_congr rfl fun S _ => ?_
  unfold claim_block_deletion_gU
  rw [show x + (n : ℝ) + (∑ i, if S i then α i else 0) = (x + ∑ i, if S i then α i else 0) + n by ring,
    Int.fract_add_intCast]

theorem claim_block_deletion_cell_iff (Q : ℕ) (hQ : 1 ≤ Q) (w : ℕ) (hw : w < Q) (x : ℝ) :
    Int.fract (x - (w : ℝ) / Q) < 1 / (Q : ℝ) ↔ ⌊(Q : ℝ) * Int.fract x⌋ = w := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hwr : (w : ℝ) + 1 ≤ Q := by exact_mod_cast hw
  set f := Int.fract x with hf
  have hf0 : 0 ≤ f := Int.fract_nonneg x
  have hf1 : f < 1 := Int.fract_lt_one x
  have hfr : Int.fract (x - (w : ℝ) / Q) = Int.fract (f - (w : ℝ) / Q) := by
    rw [show x - (w : ℝ) / Q = (f - (w : ℝ) / Q) + (⌊x⌋ : ℝ) by rw [hf, Int.fract]; ring,
      Int.fract_add_intCast]
  rw [hfr, Int.floor_eq_iff]
  constructor
  · intro h
    by_cases hneg : f - (w : ℝ) / Q < 0
    · exfalso
      have e : Int.fract (f - (w : ℝ) / Q) = f - (w : ℝ) / Q + 1 := by
        rw [Int.fract_eq_iff]
        refine ⟨?_, ?_, -1, by push_cast; ring⟩
        · have : (w : ℝ) / Q < 1 := by rw [div_lt_one hQr]; linarith
          linarith
        · linarith
      rw [e] at h
      have : 1 - (w : ℝ) / Q ≥ 1 / Q := by
        rw [ge_iff_le, div_le_iff₀ hQr, sub_mul, div_mul_cancel₀ _ hQr.ne']; linarith
      linarith
    · push_neg at hneg
      have hlt : f - (w : ℝ) / Q < 1 := by linarith [div_nonneg (Nat.cast_nonneg w) hQr.le]
      have e : Int.fract (f - (w : ℝ) / Q) = f - (w : ℝ) / Q := Int.fract_eq_self.2 ⟨hneg, hlt⟩
      rw [e] at h
      push_cast
      constructor
      · have := mul_le_mul_of_nonneg_left hneg hQr.le
        rw [mul_sub, mul_div_cancel₀ _ hQr.ne'] at this; linarith
      · have := mul_lt_mul_of_pos_left h hQr
        rw [mul_sub, mul_div_cancel₀ _ hQr.ne', mul_one_div_cancel hQr.ne'] at this; linarith
  · rintro ⟨h1, h2⟩
    push_cast at h1 h2
    have hge : (w : ℝ) / Q ≤ f := by rw [div_le_iff₀ hQr]; linarith
    have hlt : f < ((w : ℝ) + 1) / Q := by rw [lt_div_iff₀ hQr]; linarith
    have e : Int.fract (f - (w : ℝ) / Q) = f - (w : ℝ) / Q :=
      Int.fract_eq_self.2 ⟨by linarith, by
        have : ((w : ℝ) + 1) / Q ≤ 1 := by rw [div_le_one hQr]; exact hwr
        have : (w : ℝ) / Q ≥ 0 := by positivity
        linarith⟩
    rw [e]
    have : ((w : ℝ) + 1) / Q - (w : ℝ) / Q = 1 / Q := by ring
    linarith

theorem claim_block_deletion_Phi_flat (b : ℕ) (γ : ℝ) (Lx K : ℕ) (α : Fin K → ℝ) :
    claim_block_deletion_Phi b γ Lx K α = (((b ^ Lx) ^ 2 : ℕ) : ℂ)⁻¹ * ∑ w ∈ Finset.range ((b ^ Lx) ^ 2),
      claim_block_deletion_cube K α (claim_block_deletion_gU b γ Lx) ((w : ℝ) / ((b ^ Lx : ℕ) : ℝ) ^ 2) := by
  unfold claim_block_deletion_Phi
  set L := b ^ Lx with hL
  set f : ℝ → ℂ := claim_block_deletion_cube K α (claim_block_deletion_gU b γ Lx)
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  have hc : ((L ^ 2 : ℕ) : ℂ)⁻¹ = ((L : ℂ))⁻¹ * ((L : ℂ))⁻¹ := by push_cast; ring
  rw [hc, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => p.2 * L + p.1) (fun w => (w % L, w / L)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
    nlinarith
  · intro w hw
    simp only [Finset.mem_product, Finset.mem_range] at hw ⊢
    have hL0 : 0 < L := by
      rcases Nat.eq_zero_or_pos L with h | h
      · rw [h] at hw; simp at hw
      · exact h
    refine ⟨Nat.mod_lt _ hL0, ?_⟩
    rw [Nat.div_lt_iff_lt_mul hL0]; nlinarith
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    ext
    · simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.1]
    · simp only
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp.1, zero_add]
  · intro w _
    simp only
    exact Nat.div_add_mod' w L
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    congr 1
    have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    push_cast
    field_simp
    try ring

open scoped Classical in
/-- (c-core) PROVED from `claim_block_deletion_badcells` and `erdos_turan_AP`: a `K`-cube of the
circle step function `gU` averaged along a progression `θ0 + yβ`, `y < Y`, is within
`(L² + 2^K L)·Dsc + 2^{K+1}/L` of its average over the grid `w/L²`, where
`Dsc = 8/(H+1) + (1 + log H)/(Yδ)` bounds the discrepancy of the progression in arcs
(`‖hβ‖ ≥ δ` for `1 ≤ h ≤ H`). -/
theorem claim_block_deletion_ap_grid (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K : ℕ) (α : Fin K → ℝ)
    (Y : ℕ) (hY : 1 ≤ Y) (θ0 β : ℝ) (H : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (htest : ∀ h : ℕ, 1 ≤ h → h ≤ H → δ ≤ dist1 ((h : ℝ) * β)) :
    ‖((Y : ℂ))⁻¹ * ∑ y ∈ Finset.range Y,
        claim_block_deletion_cube K α (claim_block_deletion_gU b γ Lx) (θ0 + (y : ℝ) * β)
      - claim_block_deletion_Phi b γ Lx K α‖
      ≤ (((b ^ Lx : ℕ) : ℝ) ^ 2 + 2 ^ K * ((b ^ Lx : ℕ) : ℝ)) *
          (8 / ((H : ℝ) + 1) + (1 + Real.log H) / (Y * δ)) + 2 ^ (K + 1) / ((b ^ Lx : ℕ) : ℝ) := by
  set L : ℕ := b ^ Lx with hL
  have hL1 : 1 ≤ L := Nat.one_le_pow _ _ (by omega)
  set Q : ℕ := L ^ 2 with hQ
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ hL1
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ1
  have hQL : (Q : ℝ) = (L : ℝ) ^ 2 := by rw [hQ]; push_cast; ring
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  set G : ℝ → ℂ := claim_block_deletion_cube K α (claim_block_deletion_gU b γ Lx) with hG
  have hGn : ∀ θ, ‖G θ‖ ≤ 1 := fun θ => claim_block_deletion_cube_norm' K α _ (fun z => by
    unfold claim_block_deletion_gU; rw [H4.norm_e]) θ
  set Dsc : ℝ := 8 / ((H : ℝ) + 1) + (1 + Real.log H) / (Y * δ) with hDsc
  have hlogH : 0 ≤ Real.log H := Real.log_natCast_nonneg H
  have hDsc0 : 0 ≤ Dsc := by positivity
  -- the cell of a sample
  set cidx : ℕ → ℕ := fun y => (⌊(Q : ℝ) * Int.fract (θ0 + (y : ℝ) * β)⌋).toNat with hcidx
  have hcell : ∀ y, cidx y < Q := by
    intro y
    have h1 : (Q : ℝ) * Int.fract (θ0 + (y : ℝ) * β) < Q := by
      have := Int.fract_lt_one (θ0 + (y : ℝ) * β); nlinarith
    have h2 : ⌊(Q : ℝ) * Int.fract (θ0 + (y : ℝ) * β)⌋ < Q := by
      rw [Int.floor_lt]; exact_mod_cast h1
    simp only [hcidx]; omega
  -- fibre counts by Erdős–Turán
  set Nw : ℕ → ℕ := fun w => ((Finset.range Y).filter (fun y => cidx y = w)).card with hNw
  have hcount : ∀ w < Q, |(Nw w : ℝ) / Y - 1 / Q| ≤ Dsc := by
    intro w hw
    have hET := DigitSums.ErdosTuran.erdos_turan_AP Y β θ0 ((w : ℝ) / Q) (1 / Q) (by positivity)
      (by rw [div_le_one hQr]; exact_mod_cast hQ1) H (fun h hh => by
        have := htest h (Finset.mem_Icc.1 hh).1 (Finset.mem_Icc.1 hh).2
        intro h0; unfold dist1 at this; rw [h0, abs_zero] at this; linarith)
    have hrc : (DigitSums.ErdosTuran.rcount (fun t : Fin Y => (t : ℝ) * β + θ0) ((w : ℝ) / Q) (1 / Q) : ℝ)
        = Nw w := by
      unfold DigitSums.ErdosTuran.rcount
      congr 1
      rw [hNw]
      refine Finset.card_bij (fun t _ => (t : ℕ)) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine Finset.mem_filter.2 ⟨Finset.mem_range.2 t.2, ?_⟩
        have := (claim_block_deletion_cell_iff Q hQ1 w hw (θ0 + (t : ℝ) * β)).1 (by
          rw [show θ0 + (t : ℝ) * β = (t : ℝ) * β + θ0 by ring]; exact ht)
        simp only [hcidx, this, Int.toNat_natCast]
      · intro a _ b' _ h; exact Fin.ext h
      · intro y hy
        obtain ⟨hyY, hyc⟩ := Finset.mem_filter.1 hy
        refine ⟨⟨y, Finset.mem_range.1 hyY⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hfl : ⌊(Q : ℝ) * Int.fract (θ0 + (y : ℝ) * β)⌋ = w := by
          have h0 : 0 ≤ ⌊(Q : ℝ) * Int.fract (θ0 + (y : ℝ) * β)⌋ :=
            Int.floor_nonneg.2 (mul_nonneg hQr.le (Int.fract_nonneg _))
          simp only [hcidx] at hyc; omega
        have := (claim_block_deletion_cell_iff Q hQ1 w hw (θ0 + (y : ℝ) * β)).2 hfl
        rw [show (y : ℝ) * β + θ0 = θ0 + (y : ℝ) * β by ring]; exact this
    rw [hrc] at hET
    have hsum : ∑ h ∈ Finset.Icc 1 H, 1 / ((h : ℝ) * |(h : ℝ) * β - round ((h : ℝ) * β)|)
        ≤ (1 + Real.log H) / δ := by
      calc _ ≤ ∑ h ∈ Finset.Icc 1 H, (1 / δ) * (1 / (h : ℝ)) := by
            refine Finset.sum_le_sum fun h hh => ?_
            obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hh
            have hp : (0 : ℝ) < h := by exact_mod_cast h1
            have := htest h h1 h2
            unfold dist1 at this
            have hpos : 0 < |(h : ℝ) * β - round ((h : ℝ) * β)| := lt_of_lt_of_le hδ this
            rw [one_div_mul_one_div, one_div_le_one_div (mul_pos hp hpos) (mul_pos hδ hp)]
            nlinarith
        _ = (1 / δ) * ∑ i ∈ Finset.range H, (1 : ℝ) / ((i : ℝ) + 1) := by
            rw [← Finset.mul_sum]
            congr 1
            have hI : Finset.Icc 1 H = (Finset.range H).image (· + 1) := by
              ext i; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨i - 1, by omega, by omega⟩
              · rintro ⟨a, ha, rfl⟩; omega
            rw [hI, Finset.sum_image (fun a _ b _ h => by simpa using h)]
            refine Finset.sum_congr rfl fun i _ => ?_
            push_cast; ring
        _ ≤ (1 / δ) * (1 + Real.log H) := mul_le_mul_of_nonneg_left (harm_real H) (by positivity)
        _ = _ := by ring
    have e : (Nw w : ℝ) / Y - 1 / Q = ((Nw w : ℝ) - Y * (1 / Q)) / Y := by field_simp
    rw [e, abs_div, abs_of_pos hYr, div_le_iff₀ hYr]
    have : 8 * (Y : ℝ) / (H + 1) + (1 + Real.log H) / δ = Dsc * Y := by
      rw [hDsc]; field_simp
    linarith
  -- decomposition of the average
  have hsplit : ((Y : ℂ))⁻¹ * ∑ y ∈ Finset.range Y, G (θ0 + (y : ℝ) * β)
      - claim_block_deletion_Phi b γ Lx K α = ∑ w ∈ Finset.range Q,
        (((Y : ℂ))⁻¹ * ∑ y ∈ (Finset.range Y).filter (fun y => cidx y = w), G (θ0 + (y : ℝ) * β)
          - ((Q : ℂ))⁻¹ * G ((w : ℝ) / (L : ℝ) ^ 2)) := by
    rw [claim_block_deletion_Phi_flat, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    exact (Finset.sum_fiberwise_of_maps_to (fun y _ => Finset.mem_range.2 (hcell y)) _).symm
  rw [hsplit]
  refine (norm_sum_le _ _).trans ?_
  -- each cell
  have hper : ∀ y, G (θ0 + (y : ℝ) * β) = G (Int.fract (θ0 + (y : ℝ) * β)) := by
    intro y
    have := claim_block_deletion_G_int b γ Lx K α (Int.fract (θ0 + (y : ℝ) * β)) ⌊θ0 + (y : ℝ) * β⌋
    rw [Int.fract_add_floor] at this
    exact this
  have hgood : ∀ w ∈ Finset.range Q, claim_block_deletion_cellGood b γ Lx K α w →
      ‖((Y : ℂ))⁻¹ * ∑ y ∈ (Finset.range Y).filter (fun y => cidx y = w), G (θ0 + (y : ℝ) * β)
        - ((Q : ℂ))⁻¹ * G ((w : ℝ) / (L : ℝ) ^ 2)‖ ≤ Dsc := by
    intro w hw hgw
    have hconst : ∀ y ∈ (Finset.range Y).filter (fun y => cidx y = w),
        G (θ0 + (y : ℝ) * β) = G ((w : ℝ) / (L : ℝ) ^ 2) := by
      intro y hy
      have hyc := (Finset.mem_filter.1 hy).2
      have hfl : ⌊(Q : ℝ) * Int.fract (θ0 + (y : ℝ) * β)⌋ = w := by
        have h0 : 0 ≤ ⌊(Q : ℝ) * Int.fract (θ0 + (y : ℝ) * β)⌋ :=
          Int.floor_nonneg.2 (mul_nonneg hQr.le (Int.fract_nonneg _))
        simp only [hcidx] at hyc; omega
      obtain ⟨h1, h2⟩ := Int.floor_eq_iff.1 hfl
      push_cast at h1 h2
      rw [hper]
      refine hgw _ ?_ ?_
      · rw [← hQL, div_le_iff₀ hQr]; linarith
      · rw [← hQL, lt_div_iff₀ hQr]; linarith
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have e : ((Y : ℂ))⁻¹ * ((Nw w : ℕ) * G ((w : ℝ) / (L : ℝ) ^ 2)) - ((Q : ℂ))⁻¹ * G ((w : ℝ) / (L : ℝ) ^ 2)
        = ((((Nw w : ℝ) / Y - 1 / Q : ℝ)) : ℂ) * G ((w : ℝ) / (L : ℝ) ^ 2) := by
      push_cast; ring
    rw [show ((Finset.range Y).filter (fun y => cidx y = w)).card = Nw w from rfl, e, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hGn _)).trans (hcount w (Finset.mem_range.1 hw))
  have hbad : ∀ w ∈ Finset.range Q,
      ‖((Y : ℂ))⁻¹ * ∑ y ∈ (Finset.range Y).filter (fun y => cidx y = w), G (θ0 + (y : ℝ) * β)
        - ((Q : ℂ))⁻¹ * G ((w : ℝ) / (L : ℝ) ^ 2)‖ ≤ Dsc + 2 / Q := by
    intro w hw
    have h1 : ‖((Y : ℂ))⁻¹ * ∑ y ∈ (Finset.range Y).filter (fun y => cidx y = w),
        G (θ0 + (y : ℝ) * β)‖ ≤ (Nw w : ℝ) / Y := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have := norm_sum_le_of_le ((Finset.range Y).filter (fun y => cidx y = w))
        (fun y _ => hGn (θ0 + (y : ℝ) * β))
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (by simpa [hNw] using this) (by positivity)
    have h2 : ‖((Q : ℂ))⁻¹ * G ((w : ℝ) / (L : ℝ) ^ 2)‖ ≤ 1 / Q := by
      rw [norm_mul, norm_inv, Complex.norm_natCast, one_div]
      exact mul_le_of_le_one_right (by positivity) (hGn _)
    have h3 := (abs_le.1 (hcount w (Finset.mem_range.1 hw))).2
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ (Nw w : ℝ) / Y + 1 / Q := add_le_add h1 h2
      _ ≤ Dsc + 2 / Q := by
          have : (2 : ℝ) / Q = 1 / Q + 1 / Q := by ring
          linarith
  have hbc := claim_block_deletion_badcells b hb γ Lx K α
  rw [← hL] at hbc
  set Bad := (Finset.range Q).filter (fun w => ¬ claim_block_deletion_cellGood b γ Lx K α w) with hBad
  calc ∑ w ∈ Finset.range Q, ‖((Y : ℂ))⁻¹ * ∑ y ∈ (Finset.range Y).filter (fun y => cidx y = w),
        G (θ0 + (y : ℝ) * β) - ((Q : ℂ))⁻¹ * G ((w : ℝ) / (L : ℝ) ^ 2)‖
      ≤ ∑ w ∈ Finset.range Q, (Dsc + if w ∈ Bad then (2 : ℝ) / Q else 0) := by
        refine Finset.sum_le_sum fun w hw => ?_
        by_cases hg : claim_block_deletion_cellGood b γ Lx K α w
        · have : w ∉ Bad := by simp [hBad, hg]
          rw [if_neg this, add_zero]; exact hgood w hw hg
        · have : w ∈ Bad := by simp [hBad, Finset.mem_range.1 hw, hg]
          rw [if_pos this]; exact hbad w hw
    _ = Q * Dsc + Bad.card * (2 / Q) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.2 (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((L : ℝ) ^ 2 + 2 ^ K * L) * Dsc + 2 ^ (K + 1) / L := by
        rw [hQL]
        have hLr : (0 : ℝ) < L := by exact_mod_cast hL1
        have hb2 : (Bad.card : ℝ) * (2 / (L : ℝ) ^ 2) ≤ 2 ^ K * L * (2 / (L : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hbc (by positivity)
        have e : 2 ^ K * (L : ℝ) * (2 / (L : ℝ) ^ 2) = 2 ^ (K + 1) / L := by
          field_simp; ring
        have : 0 ≤ 2 ^ K * (L : ℝ) * Dsc := by positivity
        nlinarith

set_option maxHeartbeats 1000000 in
/-- (c) at one scale, PROVED from `claim_block_deletion_ap_grid`, `claim_block_deletion_g_eq` and the
first test of (9) at `v = B`, corner zero. -/
theorem claim_block_deletion_uniform_ct (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (s : Sched ct.H N) (x : ℤ)
    (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (γ ℓ θ : ℝ) (hθ : 0 < θ) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ ≤ 1 / 100)
    (hLX : ((ct.b : ℝ) ^ ct.ν) ^ θ ≤ (ct.L ℓ : ℝ)) (hYX : ((ct.b : ℝ) ^ ct.ν) ^ θ ≤ (ct.Y : ℝ))
    (hlB : ct.lexp ℓ ≤ ct.B) (hBA : ct.B ≤ ct.A)
    (hprevB : claim_block_deletion_prev ct ℓ ct.B = ct.B - ct.lexp ℓ) (hBE : ct.B ∈ ct.endpts ℓ)
    (hp : ct.pass9 s ℓ x M u t t') (K : ℕ) (h : Fin K → ℤ) :
    ‖avg ct.Y (claim_block_deletion_cube K h (claim_block_deletion_g ct s x M u t t' γ ℓ))‖
      ≤ ‖claim_block_deletion_Phi ct.b γ (ct.lexp ℓ) K (claim_block_deletion_alpha ct s x M u t t' h)‖
        + 2 ^ (K + 1) * 14 * ((ct.b : ℝ) ^ ct.ν) ^ (-(θ / 4)) := by
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  have hb1' : (1 : ℝ) < ct.b := by exact_mod_cast (by omega : 1 < ct.b)
  set X : ℝ := (ct.b : ℝ) ^ ct.ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  have hXθ0 : 0 < X ^ θ := by positivity
  set Lr : ℝ := (ct.L ℓ : ℝ) with hLr
  have hLrb : Lr = ((ct.b ^ ct.lexp ℓ : ℕ) : ℝ) := rfl
  have hL1 : 1 ≤ Lr := le_trans (Real.one_le_rpow hX1 hθ.le) hLX
  have hL0 : 0 < Lr := by linarith
  set Yr : ℝ := (ct.Y : ℝ) with hYr
  have hY1 : 1 ≤ Yr := le_trans (Real.one_le_rpow hX1 hθ.le) hYX
  have hY0 : 0 < Yr := by linarith
  have hYn : 1 ≤ ct.Y := by
    have : (1 : ℝ) ≤ (ct.Y : ℝ) := hY1
    exact_mod_cast this
  set a0 : ℤ := claim_block_deletion_a ct s x M u t t' (fun _ => false) with ha0
  set m0 : ℤ := claim_block_deletion_m ct s x M u t t' (fun _ => false) with hm0
  set U : ℝ := (ct.b : ℝ) ^ ct.B with hU
  have hU0 : 0 < U := by positivity
  set β : ℝ := (a0 : ℝ) / U with hβ
  set θ0 : ℝ := (m0 : ℝ) / U with hθ0
  -- the cube of `g` is the cube of `gU` along the progression
  have hcube : ∀ y : ℤ, claim_block_deletion_cube K h (claim_block_deletion_g ct s x M u t t' γ ℓ) y =
      claim_block_deletion_cube K (claim_block_deletion_alpha ct s x M u t t' h)
        (claim_block_deletion_gU ct.b γ (ct.lexp ℓ)) (θ0 + (y : ℝ) * β) := by
    intro y
    rw [claim_block_deletion_cube_closed, claim_block_deletion_cube_closed]
    refine Finset.prod_congr rfl fun S _ => ?_
    congr 1
    rw [claim_block_deletion_g_eq ct hb s x M u t t' γ ℓ hlB hBA hprevB, ← ha0, ← hm0]
    congr 1
    have hs1 : (((y + ∑ i, if S i then h i else 0 : ℤ)) : ℝ)
        = (y : ℝ) + ∑ i, if S i then (h i : ℝ) else 0 := by
      push_cast; congr 1
    have hs2 : (∑ i, if S i then claim_block_deletion_alpha ct s x M u t t' h i else 0)
        = (a0 : ℝ) * (∑ i, if S i then (h i : ℝ) else 0) / U := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · simp [claim_block_deletion_alpha, ha0, hU]
      · simp
    rw [hs1, hs2, hθ0, hβ]
    field_simp
    ring
  have havg : avg ct.Y (claim_block_deletion_cube K h (claim_block_deletion_g ct s x M u t t' γ ℓ)) =
      ((ct.Y : ℂ))⁻¹ * ∑ y ∈ Finset.range ct.Y,
        claim_block_deletion_cube K (claim_block_deletion_alpha ct s x M u t t' h)
          (claim_block_deletion_gU ct.b γ (ct.lexp ℓ)) (θ0 + (y : ℝ) * β) := by
    unfold avg
    rw [Ico_sum_eq_range]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hcube]; push_cast; rfl
  -- tests (9) at `v = B`, corner zero
  set H : ℕ := ct.L ℓ ^ 100 with hH
  set δ : ℝ := Yr ^ (-(1 / 4 : ℝ)) with hδ
  have hδ0 : 0 < δ := by positivity
  have htest : ∀ k : ℕ, 1 ≤ k → k ≤ H → δ ≤ dist1 ((k : ℝ) * β) := by
    intro k h1 h2
    have hLc : (1 : ℤ) ≤ (ct.L ℓ : ℤ) ^ 100 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ ct.L ℓ from
      Nat.one_le_pow _ _ (by omega)))
    have h9 := hp 1 (k : ℤ) (by norm_num) (by simpa using hLc) (by simp; omega)
      (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h2) ct.B hBE (fun _ => false)
    have := h9.1
    rw [Int.cast_natCast] at this
    rw [hβ, ← mul_div_assoc]
    exact this
  have hgrid := claim_block_deletion_ap_grid ct.b hb γ (ct.lexp ℓ) K
    (claim_block_deletion_alpha ct s x M u t t' h) ct.Y hYn θ0 β H δ hδ0 htest
  rw [havg]
  refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl (hgrid.trans ?_))
  rw [← hLrb]
  -- `L ≤ Y^ℓ`
  have hLYl : Lr ≤ Yr ^ ℓ := by
    have hlog : 0 ≤ Real.logb ct.b Yr := Real.logb_nonneg hb1' hY1
    rw [hLr]; unfold Ctx.L Ctx.lexp; push_cast
    rw [← Real.rpow_natCast]
    calc (ct.b : ℝ) ^ ((⌊ℓ * Real.logb (ct.b : ℝ) ct.Y⌋₊ : ℕ) : ℝ)
        ≤ (ct.b : ℝ) ^ (ℓ * Real.logb ct.b Yr) :=
          Real.rpow_le_rpow_of_exponent_le hb1 (Nat.floor_le (by positivity))
      _ = Yr ^ ℓ := by
          rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1'.ne' hY0]
  set q : ℝ := Yr ^ (1 / 4 : ℝ) with hq
  have hq1 : 1 ≤ q := Real.one_le_rpow hY1 (by norm_num)
  have hq0 : 0 < q := by linarith
  have hYq : Yr = q ^ 4 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hδq : δ = q⁻¹ := by rw [hδ, Real.rpow_neg hY0.le]
  have hL2 : Lr ^ 2 ≤ q := by
    calc Lr ^ 2 ≤ (Yr ^ ℓ) ^ 2 := pow_le_pow_left₀ hL0.le hLYl 2
      _ = Yr ^ (2 * ℓ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; ring_nf
      _ ≤ q := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  have hlogH : 1 + Real.log H ≤ 5 * q := by
    have hHr : (H : ℝ) = Lr ^ 100 := by rw [hH, hLr]; push_cast; ring
    rw [hHr, Real.log_pow]
    have h1 : Real.log Lr ≤ ℓ * Real.log Yr := by
      have := Real.log_le_log hL0 hLYl
      rwa [Real.log_rpow hY0] at this
    have h2 : Real.log Yr ≤ 4 * q := by
      have := Real.log_le_rpow_div hY0.le (show (0 : ℝ) < 1 / 4 by norm_num)
      rw [hq]; linarith [show Yr ^ (1 / 4 : ℝ) / (1 / 4) = 4 * Yr ^ (1 / 4 : ℝ) by ring]
    have h3 : 0 ≤ Real.log Yr := Real.log_nonneg hY1
    have h4 : ℓ * Real.log Yr ≤ (1 / 100) * Real.log Yr := mul_le_mul_of_nonneg_right hℓ h3
    push_cast
    linarith
  have hD2 : (1 + Real.log H) / (Yr * δ) ≤ 5 / q ^ 2 := by
    rw [hYq, hδq, div_le_div_iff₀ (by positivity) (by positivity)]
    have : q ^ 4 * q⁻¹ = q ^ 3 := by field_simp
    rw [this]
    have := mul_le_mul_of_nonneg_right hlogH (sq_nonneg q)
    nlinarith
  have hD1 : 8 / ((H : ℝ) + 1) ≤ 8 / Lr ^ 3 := by
    have hHr : (H : ℝ) = Lr ^ 100 := by rw [hH, hLr]; push_cast; ring
    rw [hHr]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have : Lr ^ 3 ≤ Lr ^ 100 := pow_le_pow_right₀ hL1 (by norm_num)
    linarith
  have hKpos : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  have hfac : Lr ^ 2 + 2 ^ K * Lr ≤ 2 ^ (K + 1) * Lr ^ 2 := by
    have e : (2 : ℝ) ^ (K + 1) * Lr ^ 2 = 2 ^ K * Lr ^ 2 + 2 ^ K * Lr ^ 2 := by ring
    have h1 : Lr ^ 2 ≤ 2 ^ K * Lr ^ 2 := le_mul_of_one_le_left (by positivity) hKpos
    have h2 : 2 ^ K * Lr ≤ 2 ^ K * Lr ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith
  have hinvL : 1 / Lr ≤ X ^ (-(θ / 4)) := by
    calc 1 / Lr ≤ 1 / X ^ θ := one_div_le_one_div_of_le hXθ0 hLX
      _ = X ^ (-θ) := by rw [Real.rpow_neg hX0.le, one_div]
      _ ≤ X ^ (-(θ / 4)) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hinvq : 1 / q ≤ X ^ (-(θ / 4)) := by
    have : (X ^ θ) ^ (1 / 4 : ℝ) ≤ q := Real.rpow_le_rpow hXθ0.le hYX (by norm_num)
    rw [← Real.rpow_mul hX0.le] at this
    calc 1 / q ≤ 1 / X ^ (θ * (1 / 4)) := one_div_le_one_div_of_le (by positivity) this
      _ = X ^ (-(θ / 4)) := by rw [Real.rpow_neg hX0.le, one_div]; ring_nf
  set Dsc := 8 / ((H : ℝ) + 1) + (1 + Real.log H) / (Yr * δ) with hDsc
  have hDsc0 : 0 ≤ Dsc := by
    have : 0 ≤ Real.log H := Real.log_natCast_nonneg H
    positivity
  have hDle : Dsc ≤ 8 / Lr ^ 3 + 5 / q ^ 2 := by rw [hDsc]; linarith
  have hLq : Lr ^ 2 / q ^ 2 ≤ 1 / q := by
    rw [div_le_div_iff₀ (by positivity) hq0]; nlinarith
  calc (Lr ^ 2 + 2 ^ K * Lr) * Dsc + 2 ^ (K + 1) / Lr
      ≤ 2 ^ (K + 1) * Lr ^ 2 * (8 / Lr ^ 3 + 5 / q ^ 2) + 2 ^ (K + 1) / Lr :=
        add_le_add (mul_le_mul hfac hDle hDsc0 (by positivity)) le_rfl
    _ = 2 ^ (K + 1) * (8 * (1 / Lr) + 5 * (Lr ^ 2 / q ^ 2) + 1 / Lr) := by
        field_simp
        try ring
    _ ≤ 2 ^ (K + 1) * (8 * X ^ (-(θ / 4)) + 5 * (1 / q) + X ^ (-(θ / 4))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 2 ^ (K + 1) * (8 * X ^ (-(θ / 4)) + 5 * X ^ (-(θ / 4)) + X ^ (-(θ / 4))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 ^ (K + 1) * 14 * X ^ (-(θ / 4)) := by ring

open scoped Classical in
/-- (PROVED) the guard arc count at one scale, from `erdos_turan_AP` (via
`claim_block_deletion_arc_count`) and the first test of (9) at the preceding endpoint. -/
theorem claim_block_deletion_guard_arc_ct (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (s : Sched ct.H N)
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (ℓ ρ θ : ℝ) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hLX : ((ct.b : ℝ) ^ ct.ν) ^ θ ≤ (ct.L ℓ : ℝ)) (hYX : ((ct.b : ℝ) ^ ct.ν) ^ θ ≤ (ct.Y : ℝ))
    (hLY : (ct.L ℓ : ℝ) ≤ ct.Y) (hl1 : 1 ≤ ct.lexp ℓ) (hv0A : ct.v0 ℓ ≤ ct.A)
    (hp : ct.pass9 s ℓ x M u t t') (p : (Fin N → Bool) × ℕ)
    (hpdel : p ∈ claim_block_deletion_del ct (N := N) ℓ) (hpv0 : p.2 ≠ ct.v0 ℓ) (σ : ℤ) :
    ((((Finset.range ct.Y).filter (fun y : ℕ =>
        dist1 (((claim_block_deletion_m ct s x M u t t' p.1
            + claim_block_deletion_a ct s x M u t t' p.1 * ((y : ℤ) + σ) : ℤ) : ℝ)
          / (ct.b : ℝ) ^ claim_block_deletion_prev ct ℓ p.2)
        ≤ (ct.L ℓ : ℝ) ^ (-1 - ρ) / 5 * (ct.b : ℝ) ^ p.2
          / (ct.b : ℝ) ^ claim_block_deletion_prev ct ℓ p.2)).card : ℕ) : ℝ)
      ≤ 410 * ((ct.b : ℝ) ^ ct.ν) ^ (-(min (θ * ρ) (θ / 2))) * ct.Y := by
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  have hb0 : (0 : ℝ) < ct.b := by linarith
  set X : ℝ := (ct.b : ℝ) ^ ct.ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  set c := min (θ * ρ) (θ / 2) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  set v := p.2 with hv
  set pv := claim_block_deletion_prev ct ℓ v with hpv
  have hpE : v ∈ ct.endpts ℓ := (Finset.mem_product.1 (Finset.mem_filter.1 hpdel).1).2
  obtain ⟨hpvE, hvpv⟩ := claim_block_deletion_prev_struct ct ℓ hl1 hv0A v hpE hpv0
  have hpvv : pv ≤ v := claim_block_deletion_prev_le ct ℓ v
  set Lr : ℝ := (ct.L ℓ : ℝ) with hLr
  have hLrb : Lr = (ct.b : ℝ) ^ ct.lexp ℓ := by rw [hLr]; unfold Ctx.L; push_cast; ring
  have hL1 : 1 ≤ Lr := by rw [hLrb]; exact one_le_pow₀ hb1
  have hL0 : 0 < Lr := by linarith
  set Yr : ℝ := (ct.Y : ℝ) with hYr
  have hXθ0 : 0 < X ^ θ := by positivity
  have hY1 : 1 ≤ Yr := le_trans (Real.one_le_rpow hX1 hθ.le) hYX
  have hY0 : 0 < Yr := by linarith
  -- the threshold
  set thr : ℝ := Lr ^ (-1 - ρ) / 5 * (ct.b : ℝ) ^ v / (ct.b : ℝ) ^ pv with hthr
  have hratio : (ct.b : ℝ) ^ v / (ct.b : ℝ) ^ pv ≤ Lr := by
    rw [div_le_iff₀ (by positivity), hLrb, ← pow_add]
    exact pow_le_pow_right₀ hb1 (by omega)
  have hthr_le : thr ≤ Lr ^ (-ρ) / 5 := by
    have e : Lr ^ (-ρ) = Lr ^ (-1 - ρ) * Lr := by
      rw [show -ρ = (-1 - ρ) + 1 by ring, Real.rpow_add hL0, Real.rpow_one]
    have ht : thr = Lr ^ (-1 - ρ) / 5 * ((ct.b : ℝ) ^ v / (ct.b : ℝ) ^ pv) := by rw [hthr]; ring
    rw [ht, e]
    calc Lr ^ (-1 - ρ) / 5 * ((ct.b : ℝ) ^ v / (ct.b : ℝ) ^ pv) ≤ Lr ^ (-1 - ρ) / 5 * Lr :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = Lr ^ (-1 - ρ) * Lr / 5 := by ring
  have hthr0 : 0 < thr := by positivity
  have hLρ : Lr ^ (-ρ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hthr14 : thr ≤ 1 / 4 := by linarith
  -- the progression
  set a : ℤ := claim_block_deletion_a ct s x M u t t' p.1 with ha
  set m : ℤ := claim_block_deletion_m ct s x M u t t' p.1 with hm
  set ξ : ℝ := (a : ℝ) / (ct.b : ℝ) ^ pv with hξ
  set β : ℝ := ((m + a * σ : ℤ) : ℝ) / (ct.b : ℝ) ^ pv with hβ
  have hcongr : (Finset.range ct.Y).filter (fun y : ℕ =>
      dist1 (((m + a * ((y : ℤ) + σ) : ℤ) : ℝ) / (ct.b : ℝ) ^ pv) ≤ thr) =
      (Finset.range ct.Y).filter (fun y : ℕ => dist1 ((y : ℝ) * ξ + β) ≤ thr) := by
    refine Finset.filter_congr fun y _ => ?_
    rw [show (((m + a * ((y : ℤ) + σ) : ℤ) : ℝ) / (ct.b : ℝ) ^ pv) = (y : ℝ) * ξ + β by
      rw [hξ, hβ]; push_cast; field_simp; ring]
  -- the tests (9) at the endpoint `pv`
  set H : ℕ := ct.L ℓ ^ 100 with hH
  set δ : ℝ := Yr ^ (-(1 / 4 : ℝ)) with hδ
  have hδ0 : 0 < δ := by positivity
  have htest : ∀ h : ℕ, 1 ≤ h → h ≤ H → δ ≤ dist1 ((h : ℝ) * ξ) := by
    intro h h1 h2
    have hLc : (1 : ℤ) ≤ (ct.L ℓ : ℤ) ^ 100 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ ct.L ℓ from
      Nat.one_le_pow _ _ (by omega)))
    have h9 := hp 1 (h : ℤ) (by norm_num) (by simpa using hLc) (by simp; omega)
      (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h2) pv hpvE p.1
    have := h9.1
    rw [Int.cast_natCast] at this
    rw [hξ, ← mul_div_assoc]
    exact this
  have hcount := claim_block_deletion_arc_count ct.Y ξ β thr hthr0 hthr14 H δ hδ0 htest
  rw [hcongr]
  refine hcount.trans ?_
  -- the three error terms
  have hXc : ∀ c' : ℝ, c ≤ c' → X ^ (-c') ≤ X ^ (-c) := fun c' h =>
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  -- (i) `3 thr Y ≤ X^{-c} Y`
  have hLρX : Lr ^ (-ρ) ≤ X ^ (-c) := by
    calc Lr ^ (-ρ) ≤ (X ^ θ) ^ (-ρ) := Real.rpow_le_rpow_of_nonpos hXθ0 hLX (by linarith)
      _ = X ^ (-(θ * ρ)) := by rw [← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ X ^ (-c) := hXc _ (min_le_left _ _)
  have t1 : 3 * thr * Yr ≤ X ^ (-c) * Yr := by
    have : 3 * thr ≤ X ^ (-c) := by linarith
    exact mul_le_mul_of_nonneg_right this hY0.le
  -- (ii) `8Y/(H+1) ≤ 8 X^{-c} Y`
  have hHr : (H : ℝ) = Lr ^ 100 := by rw [hH, hLr]; push_cast; ring
  have t2 : 8 * Yr / ((H : ℝ) + 1) ≤ 8 * X ^ (-c) * Yr := by
    have hLp : (X ^ θ) ^ (100 : ℕ) ≤ Lr ^ 100 := pow_le_pow_left₀ hXθ0.le hLX 100
    have hX100 : (X ^ θ) ^ (100 : ℕ) = X ^ (100 * θ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; ring_nf
    have hpos : 0 < X ^ (100 * θ) := by positivity
    have h1 : 8 * Yr / ((H : ℝ) + 1) ≤ 8 * Yr / X ^ (100 * θ) := by
      apply div_le_div_of_nonneg_left (by positivity) hpos
      rw [hHr, ← hX100]; linarith
    have h2 : 8 * Yr / X ^ (100 * θ) = 8 * X ^ (-(100 * θ)) * Yr := by
      rw [Real.rpow_neg hX0.le]; field_simp
    have h3 : X ^ (-(100 * θ)) ≤ X ^ (-c) := hXc _ (by
      have := min_le_right (θ * ρ) (θ / 2); linarith)
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) hY0.le)
  -- (iii) `(1 + log H)/δ ≤ 401 X^{-c} Y`
  have hY4 : 1 ≤ Yr ^ (1 / 4 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
  have hlogY : Real.log Yr ≤ 4 * Yr ^ (1 / 4 : ℝ) := by
    have := Real.log_le_rpow_div hY0.le (show (0 : ℝ) < 1 / 4 by norm_num)
    linarith [show Yr ^ (1 / 4 : ℝ) / (1 / 4) = 4 * Yr ^ (1 / 4 : ℝ) by ring]
  have hlogH : Real.log H ≤ 400 * Yr ^ (1 / 4 : ℝ) := by
    rw [hHr, Real.log_pow]
    have h1 := Real.log_le_log hL0 hLY
    push_cast; linarith
  have hinvδ : 1 / δ = Yr ^ (1 / 4 : ℝ) := by
    rw [hδ, Real.rpow_neg hY0.le]; field_simp
  have hhalf : Yr ^ (1 / 4 : ℝ) * Yr ^ (1 / 4 : ℝ) = Yr * Yr ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hY0, show Yr * Yr ^ (-(1 / 2 : ℝ)) = Yr ^ (1 : ℝ) * Yr ^ (-(1 / 2 : ℝ)) by
      rw [Real.rpow_one], ← Real.rpow_add hY0]; norm_num
  have hYhalf : Yr ^ (-(1 / 2 : ℝ)) ≤ X ^ (-c) := by
    calc Yr ^ (-(1 / 2 : ℝ)) ≤ (X ^ θ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hXθ0 hYX (by norm_num)
      _ = X ^ (-(θ / 2)) := by rw [← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ X ^ (-c) := hXc _ (min_le_right _ _)
  have t3 : (1 + Real.log H) / δ ≤ 401 * X ^ (-c) * Yr := by
    rw [div_eq_mul_one_div, hinvδ]
    have hlH0 : 0 ≤ Real.log H := Real.log_natCast_nonneg H
    calc (1 + Real.log H) * Yr ^ (1 / 4 : ℝ) ≤ (401 * Yr ^ (1 / 4 : ℝ)) * Yr ^ (1 / 4 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      _ = 401 * (Yr * Yr ^ (-(1 / 2 : ℝ))) := by rw [mul_assoc, hhalf]
      _ ≤ 401 * (Yr * X ^ (-c)) := by gcongr
      _ = 401 * X ^ (-c) * Yr := by ring
  have hXc0 : 0 ≤ X ^ (-c) * Yr := by positivity
  linarith

open scoped Classical in
/-- (a) guard arc count, SORRY (the analytic content of the guard, INT §8 ¶2): for a deleted block
`(ω, v)` other than the bottom one and any vertex offset `σ`, the `y < Y` with `(⌊P(z_ω)/Q⌋ +
a_ω (y + σ)) / b^{v⁻}` within `L^{-1-ρ} b^{v - v⁻}/5` of an integer (`v⁻` the preceding endpoint) have
power-small density. Proof route: `v - v⁻ ≤ ℓ''` (consecutive endpoints), so the arc has length
`≤ 2L^{-ρ}/5`; `erdos_turan_AP` (DigitSums.ErdosTuran) with `H = L^{100}` and the first test of (9)
at the endpoint `v⁻` (`‖n a_ω / b^{v⁻}‖ ≥ Y^{-1/4}`) bounds the count by
`Y (2L^{-ρ}/5 + 8 L^{-100}) + Y^{1/4}(1 + 100 log L)`; `L, Y ≥ X^θ`. -/
theorem claim_block_deletion_guard_arc (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
    ∀ p ∈ claim_block_deletion_del (cts ν) (N := N) ℓ, p.2 ≠ (cts ν).v0 ℓ → ∀ σ : ℤ,
      ((((Finset.range (cts ν).Y).filter (fun y : ℕ =>
          dist1 (((claim_block_deletion_m (cts ν) s x M u t t' p.1
              + claim_block_deletion_a (cts ν) s x M u t t' p.1 * ((y : ℤ) + σ) : ℤ) : ℝ)
            / ((cts ν).b : ℝ) ^ claim_block_deletion_prev (cts ν) ℓ p.2)
          ≤ ((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 5 * ((cts ν).b : ℝ) ^ p.2
            / ((cts ν).b : ℝ) ^ claim_block_deletion_prev (cts ν) ℓ p.2)).card : ℕ) : ℝ)
        ≤ C * ((b : ℝ) ^ ν) ^ (-c) * (cts ν).Y)) := by
  refine regime_mono b P (regime_and (claim_block_deletion_LY b hb P hd)
    (claim_block_deletion_Bmem b hb P hd)) ?_
  rintro pr ⟨hLY, hBm⟩ ν1 bands hbands
  refine ⟨1, one_pos, fun ℓ hℓ hℓ1 Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨θ, hθ, νL, HL⟩ := hLY ν1 bands hbands ℓ hℓ hℓ1.le
  obtain ⟨νB, HB⟩ := hBm ν1 bands hbands ℓ hℓ
  refine ⟨min (θ * ρ) (θ / 2), lt_min (by positivity) (by positivity), 410, by norm_num,
    max νL νB, ?_⟩
  intro ν hν N hN s hs x hx M hM u hu t ht t' ht' hp p hpdel hpv0 σ
  obtain ⟨hLX, hYX, hLY', hl1⟩ := HL ν (le_trans (le_max_left _ _) hν)
  have hv0A := (HB ν (le_trans (le_max_right _ _) hν)).1
  exact claim_block_deletion_guard_arc_ct (⟨b, P, pr, ν, bands ν⟩ : Ctx) hb s x M u t t' ℓ ρ θ hρ hθ
    hLX hYX hLY' hl1 hv0A hp p hpdel hpv0 σ

open scoped Classical in
/-- (a) guard cost, PROVED from `claim_block_deletion_guard_arc` (and `claim_block_deletion_Kbound`):
INT §8 ¶2 "At each other step the two copies agree off a guard of relative width `O(L^{-ρ})` at the
lower edge of that block by (9) at the preceding endpoint ... The bottom block is invariant exactly."
The set of `y < Y` at which some deleted block factor changes under its own step direction, at some
vertex of the corresponding face, has power-small density. -/
theorem claim_block_deletion_guard (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
    ∀ τ ∈ Fintype.piFinset (claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D),
    ∀ τ' ∈ Fintype.piFinset (claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D),
      ((((Finset.range (cts ν).Y).filter (fun y : ℕ =>
          ∃ p ∈ claim_block_deletion_del (cts ν) (N := N) ℓ,
          ∃ j, (claim_block_deletion_steps (cts ν) (N := N) ℓ D).get j = some p ∧
          ∃ S : Fin (claim_block_deletion_K (cts ν) (N := N) ℓ D) → Bool, S j = false ∧
            claim_block_deletion_phi (cts ν) s x M u t t' γ ℓ p
                ((y : ℤ) + (∑ i, if S i then (τ - τ') i else 0) + (τ - τ') j) ≠
              claim_block_deletion_phi (cts ν) s x M u t t' γ ℓ p
                ((y : ℤ) + ∑ i, if S i then (τ - τ') i else 0))).card : ℕ) : ℝ)
        ≤ C * ((b : ℝ) ^ ν) ^ (-c) * (cts ν).Y)) := by
  refine regime_mono b P (regime_and (claim_block_deletion_guard_arc b hb P hd hlead γ hγ D)
    (claim_block_deletion_Kbound b hb P hd)) ?_
  rintro pr ⟨hA, hK⟩ ν1 bands hbands
  obtain ⟨ℓ0, hℓ0, HA⟩ := hA ν1 bands hbands
  have HK := hK ν1 bands hbands
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨c, hc, C, hC, ν0, HA'⟩ := HA ℓ hℓ hℓ' Nmax ρ hρ hρ'
  obtain ⟨E0, νK, HK'⟩ := HK ℓ hℓ
  set Kmax := 2 ^ Nmax * E0 + D + 2 with hKmax
  refine ⟨c, hc, ((2 ^ Nmax * E0 * 2 ^ Kmax : ℕ) : ℝ) * C, by positivity, max ν0 νK, ?_⟩
  intro ν hν N hN s hs x hx M hM u hu t ht t' ht' hp τ hτ τ' hτ'
  have harc := HA' ν (le_trans (le_max_left _ _) hν) N hN s hs x hx M hM u hu t ht t' ht' hp
  have hE0 := HK' ν (le_trans (le_max_right _ _) hν)
  have hbct : 2 ≤ (⟨b, P, pr, ν, bands ν⟩ : Ctx).b := hb
  set η : ℝ := ((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ : ℝ) ^ (-1 - ρ) / 5 with hη
  set I := ((claim_block_deletion_del (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ).filter (fun p => p.2 ≠ (⟨b, P, pr, ν, bands ν⟩ : Ctx).v0 ℓ)) ×ˢ
    (Finset.univ : Finset (Fin (claim_block_deletion_K (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D) → Bool)) with hI
  set Arc : ((Fin N → Bool) × ℕ) × (Fin (claim_block_deletion_K (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D) → Bool) → Finset ℕ := fun q =>
    (Finset.range (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y).filter (fun y : ℕ =>
      dist1 (((claim_block_deletion_m (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' q.1.1
          + claim_block_deletion_a (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' q.1.1
            * ((y : ℤ) + ∑ i, if q.2 i then (τ - τ') i else 0) : ℤ) : ℝ)
        / ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ claim_block_deletion_prev (⟨b, P, pr, ν, bands ν⟩ : Ctx) ℓ q.1.2)
      ≤ ((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ : ℝ) ^ (-1 - ρ) / 5 * ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ q.1.2
        / ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ claim_block_deletion_prev (⟨b, P, pr, ν, bands ν⟩ : Ctx) ℓ q.1.2) with hArc
  have hArcC : ∀ q ∈ I, ((Arc q).card : ℝ) ≤ C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y := by
    intro q hq
    obtain ⟨hq1, -⟩ := Finset.mem_product.1 hq
    obtain ⟨hpdel, hpv0⟩ := Finset.mem_filter.1 hq1
    exact harc q.1 hpdel hpv0 _
  have hcardI : (I.card : ℝ) ≤ ((2 ^ Nmax * E0 * 2 ^ Kmax : ℕ) : ℝ) := by
    have h1 : I.card ≤ (claim_block_deletion_del (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ).card * 2 ^ (claim_block_deletion_K (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D) := by
      rw [hI, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    have h2 : (claim_block_deletion_del (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ).card ≤ 2 ^ Nmax * E0 := by
      unfold claim_block_deletion_del
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
    have h3 : (claim_block_deletion_K (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D) ≤ Kmax := by
      have := claim_block_deletion_K_le (⟨b, P, pr, ν, bands ν⟩ : Ctx) N ℓ D
      have h4 : 2 ^ N * ((⟨b, P, pr, ν, bands ν⟩ : Ctx).endpts ℓ).card ≤ 2 ^ Nmax * E0 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
      omega
    have h5 : 2 ^ (claim_block_deletion_K (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D) ≤ 2 ^ Kmax := Nat.pow_le_pow_right (by norm_num) h3
    exact_mod_cast h1.trans (Nat.mul_le_mul h2 h5)
  have hsub : ((Finset.range (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y).filter (fun y : ℕ =>
      ∃ p ∈ claim_block_deletion_del (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ,
      ∃ j, (claim_block_deletion_steps (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D).get j = some p ∧
      ∃ S : Fin (claim_block_deletion_K (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D) → Bool, S j = false ∧
        claim_block_deletion_phi (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' γ ℓ p
            ((y : ℤ) + (∑ i, if S i then (τ - τ') i else 0) + (τ - τ') j) ≠
          claim_block_deletion_phi (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' γ ℓ p
            ((y : ℤ) + ∑ i, if S i then (τ - τ') i else 0))) ⊆ I.biUnion Arc := by
    intro y hy
    obtain ⟨hyY, p, hpdel, j, hj, S, hSj, hne⟩ := Finset.mem_filter.1 hy
    have hpE : p.2 ∈ (⟨b, P, pr, ν, bands ν⟩ : Ctx).endpts ℓ := (Finset.mem_product.1 (Finset.mem_filter.1 hpdel).1).2
    have hpv : p.2 ≤ (⟨b, P, pr, ν, bands ν⟩ : Ctx).A := claim_block_deletion_endpts_le (⟨b, P, pr, ν, bands ν⟩ : Ctx) ℓ _ hpE
    have hτj : τ j ∈ claim_block_deletion_T (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D j := Fintype.mem_piFinset.1 hτ j
    have hτ'j : τ' j ∈ claim_block_deletion_T (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D j := Fintype.mem_piFinset.1 hτ' j
    have hTj : claim_block_deletion_T (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D j =
        claim_block_deletion_Tstep (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ (some p) := by
      unfold claim_block_deletion_T; rw [hj]
    rw [hTj] at hτj hτ'j
    simp only [claim_block_deletion_Tstep] at hτj hτ'j
    by_cases h0 : p.2 = (⟨b, P, pr, ν, bands ν⟩ : Ctx).v0 ℓ
    · exfalso
      rw [if_pos h0] at hτj hτ'j
      obtain ⟨n, hn, hnτ⟩ := Finset.mem_image.1 hτj
      obtain ⟨n', hn', hnτ'⟩ := Finset.mem_image.1 hτ'j
      have hd1 := (Finset.mem_filter.1 hn).2
      have hd2 := (Finset.mem_filter.1 hn').2
      apply hne
      refine claim_block_deletion_phi_shift0 (⟨b, P, pr, ν, bands ν⟩ : Ctx) hbct s x M u t t' γ ℓ p hpv _ _ ?_
      change _ ∣ τ j - τ' j
      rw [← hnτ, ← hnτ', h0]
      exact dvd_sub (by exact_mod_cast hd1) (by exact_mod_cast hd2)
    · rw [if_neg h0] at hτj hτ'j
      obtain ⟨n, hn, hnτ⟩ := Finset.mem_image.1 hτj
      obtain ⟨n', hn', hnτ'⟩ := Finset.mem_image.1 hτ'j
      have hd1 := (Finset.mem_filter.1 hn).2
      have hd2 := (Finset.mem_filter.1 hn').2
      refine Finset.mem_biUnion.2 ⟨(p, S), Finset.mem_product.2
        ⟨Finset.mem_filter.2 ⟨hpdel, h0⟩, Finset.mem_univ _⟩, ?_⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Finset.mem_range.1 hyY), ?_⟩
      by_contra hfar
      push_neg at hfar
      apply hne
      refine claim_block_deletion_phi_shift (⟨b, P, pr, ν, bands ν⟩ : Ctx) hbct s x M u t t' γ ℓ p hpv _ _ η ?_ hfar
      change dist1 (_ * (((τ j - τ' j : ℤ)) : ℝ) / _) ≤ _
      have e : (claim_block_deletion_a (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' p.1 : ℝ) * (((τ j - τ' j : ℤ)) : ℝ)
          / ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ p.2 = (claim_block_deletion_a (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' p.1 : ℝ) * (n : ℝ)
            / ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ p.2 - (claim_block_deletion_a (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' p.1 : ℝ) * (n' : ℝ)
            / ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ p.2 := by
        rw [← hnτ, ← hnτ']; push_cast; ring
      rw [e]
      refine (claim_block_deletion_dist1_sub _ _).trans ?_
      rw [hη]; linarith
  have hfin := Finset.card_le_card hsub
  have hbu := Finset.card_biUnion_le (s := I) (t := Arc)
  have hsum : (∑ q ∈ I, ((Arc q).card : ℝ)) ≤ I.card * (C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hArcC
  have hX0 : 0 ≤ C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y := by positivity
  calc _ ≤ ((I.biUnion Arc).card : ℝ) := by exact_mod_cast hfin
    _ ≤ ∑ q ∈ I, ((Arc q).card : ℝ) := by exact_mod_cast hbu
    _ ≤ I.card * (C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y) := hsum
    _ ≤ ((2 ^ Nmax * E0 * 2 ^ Kmax : ℕ) : ℝ) * (C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y) :=
        mul_le_mul_of_nonneg_right hcardI hX0
    _ = _ := by ring

open scoped Classical in
/-- (a) PROVED from the guard cost and the algebra (block factorization `claim_block_deletion_F0_eq`,
multiplicativity `claim_block_deletion_cube_prod`, pairing `claim_block_deletion_cube_cancel`):
INT §8 ¶1–2, "Delete every block except the retained one by a separate differencing step in y".
For every pair of draw vectors in the support of the laws, the cube of the digit part `F0` agrees
with the cube of the retained block `g` up to a power. -/
theorem claim_block_deletion_delete (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
    ∀ τ ∈ Fintype.piFinset (claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D),
    ∀ τ' ∈ Fintype.piFinset (claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D),
      ‖avg (cts ν).Y (claim_block_deletion_cube _ (τ - τ')
          (claim_block_deletion_F0 (cts ν) s x M u t t' γ))‖
        ≤ ‖avg (cts ν).Y (claim_block_deletion_cube _ (τ - τ')
            (claim_block_deletion_g (cts ν) s x M u t t' γ ℓ))‖ + C * ((b : ℝ) ^ ν) ^ (-c))) := by
  refine regime_mono b P (regime_and (claim_block_deletion_guard b hb P hd hlead γ hγ D)
    (claim_block_deletion_Bmem b hb P hd)) ?_
  rintro pr ⟨hG, hBm⟩ ν1 bands hbands
  obtain ⟨ℓ0, hℓ0, HG⟩ := hG ν1 bands hbands
  have HB := hBm ν1 bands hbands
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨c, hc, C, hC, ν0, HG'⟩ := HG ℓ hℓ hℓ' Nmax ρ hρ hρ'
  obtain ⟨νB, HB'⟩ := HB ℓ hℓ
  refine ⟨c, hc, 2 * C, by positivity, max ν0 νB, ?_⟩
  intro ν hν N hN s hs x hx M hM u hu t ht t' ht' hp τ hτ τ' hτ'
  have hbad := HG' ν (le_trans (le_max_left _ _) hν) N hN s hs x hx M hM u hu t ht t' ht' hp
    τ hτ τ' hτ'
  have hBmem := (HB' ν (le_trans (le_max_right _ _) hν)).2
  have hbct : 2 ≤ (⟨b, P, pr, ν, bands ν⟩ : Ctx).b := hb
  have hφn : ∀ p z, ‖claim_block_deletion_phi (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' γ ℓ p z‖ = 1 :=
    fun p z => by simp only [claim_block_deletion_phi, GCSAux.norm_cpow, H4.norm_e]
  have hsplit := claim_block_deletion_F0_eq (⟨b, P, pr, ν, bands ν⟩ : Ctx) hbct s x M u t t' γ ℓ
  have hF0n : ∀ z, ‖claim_block_deletion_F0 (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' γ z‖ ≤ 1 :=
    fun z => by rw [hsplit, norm_prod]; exact le_of_eq (Finset.prod_eq_one fun p _ => hφn p z)
  have hgn : ∀ z, ‖claim_block_deletion_g (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' γ ℓ z‖ ≤ 1 :=
    fun z => le_of_eq (hφn _ z)
  have key := claim_block_deletion_avg_close _ _ _
    (claim_block_deletion_cube_norm _ (τ - τ') _ hF0n) (claim_block_deletion_cube_norm _ (τ - τ') _ hgn)
    _ ?_ _ hbad (by positivity)
  · linarith
  intro y hyY hy
  have hfilt : ((Finset.univ : Finset (Fin N → Bool)) ×ˢ (⟨b, P, pr, ν, bands ν⟩ : Ctx).endpts ℓ).filter
      (fun p => p.1 = (fun _ => false) ∧ p.2 = (⟨b, P, pr, ν, bands ν⟩ : Ctx).B)
        = {((fun _ => false), (⟨b, P, pr, ν, bands ν⟩ : Ctx).B)} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, h1, h2⟩; exact Prod.ext h1 h2
    · rintro rfl; exact ⟨hBmem, rfl, rfl⟩
  rw [show claim_block_deletion_F0 (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' γ = fun z => _ from
    funext hsplit, claim_block_deletion_cube_prod, ← Finset.prod_filter_mul_prod_filter_not _
    (fun p => p.1 = (fun _ => false) ∧ p.2 = (⟨b, P, pr, ν, bands ν⟩ : Ctx).B), hfilt,
    Finset.prod_singleton]
  have hone : ∀ p ∈ ((Finset.univ : Finset (Fin N → Bool)) ×ˢ (⟨b, P, pr, ν, bands ν⟩ : Ctx).endpts ℓ).filter
      (fun p => ¬ (p.1 = (fun _ => false) ∧ p.2 = (⟨b, P, pr, ν, bands ν⟩ : Ctx).B)),
      claim_block_deletion_cube _ (τ - τ')
        (claim_block_deletion_phi (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' γ ℓ p) y = 1 := by
    intro p hpdel
    have hpdel' : p ∈ claim_block_deletion_del (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ := by
      unfold claim_block_deletion_del; convert hpdel
    have hmem : some p ∈ claim_block_deletion_steps (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D := by
      unfold claim_block_deletion_steps
      exact List.mem_append_left _ (List.mem_map.2 ⟨p, Finset.mem_toList.2 hpdel', rfl⟩)
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 hmem
    refine claim_block_deletion_cube_cancel _ (τ - τ') _ (hφn p) j y fun S hS => ?_
    by_contra hne
    exact hy (Finset.mem_filter.2 ⟨Finset.mem_range.2 hyY, p, hpdel', j, hj, S, hS, hne⟩)
  rw [Finset.prod_eq_one hone, mul_one]
  rfl

/-- (c) PROVED from `claim_block_deletion_uniform_ct` (hence from `claim_block_deletion_ap_grid`):
INT §8 ¶3 "Replace the scaled base `(P(z_0)/Q + a_0 y)/U` modulo one by uniform at cost
`O(2^{K'} L L^{-12})` by discrepancy and the number of jumps" (discrepancy from (9) at `v = B`,
corner zero, by Erdős–Turán; the cube of `g` is a step function of the base with `≤ 2^{K'} L` jumps). -/
theorem claim_block_deletion_uniform (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
    ∀ τ ∈ Fintype.piFinset (claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D),
    ∀ τ' ∈ Fintype.piFinset (claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D),
      ‖avg (cts ν).Y (claim_block_deletion_cube _ (τ - τ')
          (claim_block_deletion_g (cts ν) s x M u t t' γ ℓ))‖
        ≤ ‖claim_block_deletion_Phi b γ ((cts ν).lexp ℓ) _
            (claim_block_deletion_alpha (cts ν) s x M u t t' (τ - τ'))‖
          + C * ((b : ℝ) ^ ν) ^ (-c))) := by
  refine regime_mono b P (regime_and (claim_block_deletion_LY b hb P hd)
    (regime_and (claim_block_deletion_scales b hb P hd) (claim_block_deletion_Kbound b hb P hd))) ?_
  rintro pr ⟨hLY, hSc, hK⟩ ν1 bands hbands
  refine ⟨1 / 100, by norm_num, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨θ, hθ, νL, HL⟩ := hLY ν1 bands hbands ℓ hℓ (by linarith)
  obtain ⟨νS, HS⟩ := hSc ν1 bands hbands ℓ hℓ
  obtain ⟨E0, νK, HK⟩ := hK ν1 bands hbands ℓ hℓ
  set Kmax := 2 ^ Nmax * E0 + D + 2 with hKmax
  refine ⟨θ / 4, by positivity, 2 ^ (Kmax + 1) * 14, by positivity,
    max (max νL νS) (max νK 200), ?_⟩
  intro ν hν N hN s hs x hx M hM u hu t ht t' ht' hp τ hτ τ' hτ'
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνS : νS ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνK : νK ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν200 : 200 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  obtain ⟨hLX, hYX, -, hl1⟩ := HL ν hνL
  obtain ⟨hc, hlν, hB5, hBA⟩ := HS ν hνS
  have hE0 := HK ν hνK
  have hνr : (200 : ℝ) ≤ ν := by exact_mod_cast hν200
  have hcB : ⌈(0.01 : ℝ) * Real.logb (⟨b, P, pr, ν, bands ν⟩ : Ctx).b (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y⌉₊ + (⟨b, P, pr, ν, bands ν⟩ : Ctx).lexp ℓ < (⟨b, P, pr, ν, bands ν⟩ : Ctx).B := by
    have h1 : ((⌈(0.01 : ℝ) * Real.logb (⟨b, P, pr, ν, bands ν⟩ : Ctx).b (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y⌉₊ + (⟨b, P, pr, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ) < (⟨b, P, pr, ν, bands ν⟩ : Ctx).B := by
      push_cast
      have : ℓ * ν ≤ ν / 100 := by nlinarith
      linarith
    exact_mod_cast h1
  obtain ⟨hlB, hprevB, hBE, -, -⟩ := claim_block_deletion_prev_B (⟨b, P, pr, ν, bands ν⟩ : Ctx) ℓ hl1 hcB hBA
  have hu := claim_block_deletion_uniform_ct (⟨b, P, pr, ν, bands ν⟩ : Ctx) hb s x M u t t' γ ℓ θ hθ hℓ (by linarith) hLX hYX
    hlB hBA hprevB hBE hp _ (τ - τ')
  refine hu.trans (add_le_add le_rfl ?_)
  have hKle : claim_block_deletion_K (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D ≤ Kmax := by
    have := claim_block_deletion_K_le (⟨b, P, pr, ν, bands ν⟩ : Ctx) N ℓ D
    have h4 : 2 ^ N * ((⟨b, P, pr, ν, bands ν⟩ : Ctx).endpts ℓ).card ≤ 2 ^ Nmax * E0 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
    omega
  have h2 : (2 : ℝ) ^ (claim_block_deletion_K (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D + 1) ≤ 2 ^ (Kmax + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (0 : ℝ) ≤ ((b : ℝ) ^ ν) ^ (-(θ / 4)) := by positivity
  calc (2 : ℝ) ^ (claim_block_deletion_K (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D + 1) * 14 * (((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).ν) ^ (-(θ / 4))
      ≤ 2 ^ (Kmax + 1) * 14 * ((b : ℝ) ^ ν) ^ (-(θ / 4)) := by
        apply mul_le_mul_of_nonneg_right _ h3
        linarith

/-- (PROVED) the expectation of a product of one-coordinate functions of the direction vector
factorizes over the (independent) steps. -/
theorem claim_block_deletion_E_prod : ∀ (K : ℕ) (T : Fin K → Finset ℤ) (π : Fin K → ℤ → ℝ)
    (f : Fin K → ℤ → ℝ), claim_block_deletion_E T π (fun h => ∏ i, f i (h i)) =
      ∏ i, ∑ a ∈ T i, ∑ a' ∈ T i, π i a * π i a' * f i (a - a') := by
  intro K
  induction K with
  | zero => intro T π f; simp [claim_block_deletion_E]
  | succ K ih =>
    intro T π f
    rw [claim_block_deletion_E_succ, Fin.prod_univ_succ]
    have hrw : ∀ a a' : ℤ, claim_block_deletion_E (Fin.tail T) (fun i => π i.succ)
        (fun h' => ∏ i, f i ((Fin.cons (a - a') h' : Fin (K + 1) → ℤ) i))
        = f 0 (a - a') * ∏ i : Fin K, ∑ c ∈ T i.succ, ∑ c' ∈ T i.succ,
            π i.succ c * π i.succ c' * f i.succ (c - c') := by
      intro a a'
      have : (fun h' : Fin K → ℤ => ∏ i, f i ((Fin.cons (a - a') h' : Fin (K + 1) → ℤ) i))
          = fun h' => (∏ i : Fin K, f i.succ (h' i)) * f 0 (a - a') := by
        funext h'; rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
      rw [this, claim_block_deletion_E_smul, ih (Fin.tail T) (fun i => π i.succ) (fun i => f i.succ)]
      simp only [Fin.tail]
      ring
    simp_rw [hrw]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a' _ => ?_
    ring

/-- (PROVED) Erdős–Turán count for a progression, with the harmonic sum bounded by the tests. -/
theorem claim_block_deletion_ET_count (T : ℕ) (ξ β0 α ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (H : ℕ)
    (δ : ℝ) (hδ : 0 < δ) (htest : ∀ h : ℕ, 1 ≤ h → h ≤ H → δ ≤ dist1 ((h : ℝ) * ξ)) :
    (DigitSums.ErdosTuran.rcount (fun t : Fin T => (t : ℝ) * ξ + β0) α ℓ : ℝ)
      ≤ T * ℓ + 8 * T / ((H : ℝ) + 1) + (1 + Real.log H) / δ := by
  have hET := DigitSums.ErdosTuran.erdos_turan_AP T ξ β0 α ℓ hℓ0 hℓ1 H (fun h hh => by
    have := htest h (Finset.mem_Icc.1 hh).1 (Finset.mem_Icc.1 hh).2
    intro h0; unfold dist1 at this; rw [h0, abs_zero] at this; linarith)
  have hsum : ∑ h ∈ Finset.Icc 1 H, 1 / ((h : ℝ) * |(h : ℝ) * ξ - round ((h : ℝ) * ξ)|)
      ≤ (1 + Real.log H) / δ := by
    calc _ ≤ ∑ h ∈ Finset.Icc 1 H, (1 / δ) * (1 / (h : ℝ)) := by
          refine Finset.sum_le_sum fun h hh => ?_
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hh
          have hp : (0 : ℝ) < h := by exact_mod_cast h1
          have := htest h h1 h2
          unfold dist1 at this
          have hpos : 0 < |(h : ℝ) * ξ - round ((h : ℝ) * ξ)| := lt_of_lt_of_le hδ this
          rw [one_div_mul_one_div, one_div_le_one_div (mul_pos hp hpos) (mul_pos hδ hp)]
          nlinarith
      _ = (1 / δ) * ∑ i ∈ Finset.range H, (1 : ℝ) / ((i : ℝ) + 1) := by
          rw [← Finset.mul_sum]
          congr 1
          have hI : Finset.Icc 1 H = (Finset.range H).image (· + 1) := by
            ext i; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨i - 1, by omega, by omega⟩
            · rintro ⟨a, ha, rfl⟩; omega
          rw [hI, Finset.sum_image (fun a _ b _ h => by simpa using h)]
          refine Finset.sum_congr rfl fun i _ => ?_
          push_cast; ring
      _ ≤ (1 / δ) * (1 + Real.log H) := mul_le_mul_of_nonneg_left (harm_real H) (by positivity)
      _ = _ := by ring
  have := (abs_le.1 hET).2
  linarith

/-- (PROVED) `⌊L x⌋ ≡ k (mod L)` iff `x mod 1` lies in the arc `[k/L, (k+1)/L)`. -/
theorem claim_block_deletion_res_iff (L : ℕ) (hL : 1 ≤ L) (x : ℝ) (k : ZMod L) :
    (((⌊(L : ℝ) * x⌋ : ℤ) : ZMod L) = k) ↔ Int.fract (x - ((k.val : ℕ) : ℝ) / L) < 1 / (L : ℝ) := by
  haveI : NeZero L := ⟨by omega⟩
  have hk : k = (((k.val : ℕ) : ℤ) : ZMod L) := by simp
  have hkv : k.val < L := ZMod.val_lt k
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  rw [claim_block_deletion_cell_iff L hL k.val hkv x]
  have key : ⌊(L : ℝ) * Int.fract x⌋ = ⌊(L : ℝ) * x⌋ - L * ⌊x⌋ := by
    rw [Int.fract, mul_sub, show (L : ℝ) * (⌊x⌋ : ℝ) = (((L : ℤ) * ⌊x⌋ : ℤ) : ℝ) by push_cast; ring,
      Int.floor_sub_intCast]
  have h0 : 0 ≤ ⌊(L : ℝ) * Int.fract x⌋ := Int.floor_nonneg.2 (mul_nonneg hLr.le (Int.fract_nonneg x))
  have h1 : ⌊(L : ℝ) * Int.fract x⌋ < L := by
    rw [Int.floor_lt]; push_cast
    have := Int.fract_lt_one x; nlinarith
  have hmod : ⌊(L : ℝ) * x⌋ % (L : ℤ) = ⌊(L : ℝ) * Int.fract x⌋ := by
    rw [key]
    have : ⌊(L : ℝ) * x⌋ = (⌊(L : ℝ) * x⌋ - L * ⌊x⌋) + L * ⌊x⌋ := by ring
    conv_lhs => rw [this]
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by rw [← key]; exact h0) (by rw [← key]; exact h1)]
  conv_lhs => rw [hk]
  rw [ZMod.intCast_eq_intCast_iff', hmod, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hkv)]

open scoped Classical in
/-- (PROVED) the unrestricted step: two independent uniform draws from `[0, J)` put mass
`≤ 1/L + 8/(H+1) + (1 + log H)/(Jδ)` on each residue of `⌊L β (t - t')⌋ mod L`, given `‖hβ‖ ≥ δ`
for `1 ≤ h ≤ H` (geometric summation via Erdős–Turán). -/
theorem claim_block_deletion_step_free (L J H : ℕ) (hL : 1 ≤ L) (hJ : 1 ≤ J) (β δ : ℝ) (hδ : 0 < δ)
    (htest : ∀ h : ℕ, 1 ≤ h → h ≤ H → δ ≤ dist1 ((h : ℝ) * β)) (k : ZMod L) :
    ∑ a ∈ (Finset.range J).image (fun τ : ℕ => (τ : ℤ)), ∑ a' ∈ (Finset.range J).image (fun τ : ℕ => (τ : ℤ)),
      (((Finset.range J).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ *
        (((Finset.range J).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ *
        (if (((⌊(L : ℝ) * (β * ((a - a' : ℤ) : ℝ))⌋ : ℤ) : ZMod L) = k) then 1 else 0)
      ≤ 1 / L + 8 / ((H : ℝ) + 1) + (1 + Real.log H) / (J * δ) := by
  have hinj : Function.Injective (fun τ : ℕ => (τ : ℤ)) := Nat.cast_injective
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  -- for each `a'`, count the `a`
  have hcount : ∀ n' ∈ Finset.range J, ∑ n ∈ Finset.range J,
      (if (((⌊(L : ℝ) * (β * ((((n : ℕ) : ℤ) - ((n' : ℕ) : ℤ) : ℤ) : ℝ))⌋ : ℤ) : ZMod L) = k) then (1 : ℝ) else 0)
      ≤ J * (1 / L) + 8 * J / ((H : ℝ) + 1) + (1 + Real.log H) / δ := by
    intro n' _
    have hrc := claim_block_deletion_ET_count J β (-(n' : ℝ) * β) ((k.val : ℝ) / L) (1 / L)
      (by positivity) (by rw [div_le_one hLr]; exact_mod_cast hL) H δ hδ htest
    refine le_trans (le_of_eq ?_) hrc
    rw [Finset.sum_boole]
    unfold DigitSums.ErdosTuran.rcount
    congr 1
    refine Finset.card_bij (fun n _ => (⟨n, Finset.mem_range.1 (Finset.mem_filter.1 ‹_›).1⟩ : Fin J)) ?_ ?_ ?_
    · intro n hn
      obtain ⟨_, hc⟩ := Finset.mem_filter.1 hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := (claim_block_deletion_res_iff L hL _ k).1 hc
      push_cast at this ⊢
      rw [show (n : ℝ) * β + -(n' : ℝ) * β - (k.val : ℝ) / L = β * ((n : ℝ) - n') - (k.val : ℝ) / L by ring]
      exact this
    · intro a _ b _ h; simpa using h
    · intro t ht
      refine ⟨t, Finset.mem_filter.2 ⟨Finset.mem_range.2 t.2, ?_⟩, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      apply (claim_block_deletion_res_iff L hL _ k).2
      push_cast
      rw [show β * ((t : ℝ) - n') - (k.val : ℝ) / L = (t : ℝ) * β + -(n' : ℝ) * β - (k.val : ℝ) / L by ring]
      exact ht
  calc _ = ((J : ℝ)⁻¹ * (J : ℝ)⁻¹) * ∑ n' ∈ Finset.range J, ∑ n ∈ Finset.range J,
          (if (((⌊(L : ℝ) * (β * ((((n : ℕ) : ℤ) - ((n' : ℕ) : ℤ) : ℤ) : ℝ))⌋ : ℤ) : ZMod L) = k)
            then (1 : ℝ) else 0) := by
        simp only [Finset.sum_image (fun a _ b _ h => hinj h)]
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ((J : ℝ)⁻¹ * (J : ℝ)⁻¹) * ∑ _n' ∈ Finset.range J,
          (J * (1 / L) + 8 * J / ((H : ℝ) + 1) + (1 + Real.log H) / δ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcount) (by positivity)
    _ = 1 / L + 8 / ((H : ℝ) + 1) + (1 + Real.log H) / (J * δ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
        try ring

/-- (PROVED) the bottom step: draws are the multiples of `V0 = b^{v0}` below `J`; their differences put
mass `≤ (9 + 34b) L^ρ / L` on each residue of `⌊L a_0 (t - t')/U⌋ mod L` (Erdős–Turán with the second
test of (9), `J/V0 ≫ Y^{7/16}`). -/
theorem claim_block_deletion_step_bottom_ct (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (s : Sched ct.H N)
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (ℓ ρ : ℝ) (D : ℕ) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ ≤ 1 / 100) (hρ : 0 < ρ) (hY16 : (2 : ℝ) ^ 16 ≤ (ct.Y : ℝ)) (hl1 : 1 ≤ ct.lexp ℓ)
    (hBE : ct.B ∈ ct.endpts ℓ) (hp : ct.pass9 s ℓ x M u t t')
    (i : Fin (claim_block_deletion_K ct (N := N) ℓ D)) (p : (Fin N → Bool) × ℕ)
    (hcase : (claim_block_deletion_steps ct (N := N) ℓ D).get i = some p) (h0 : p.2 = ct.v0 ℓ)
    (k : ZMod (ct.b ^ ct.lexp ℓ)) :
    ∑ a ∈ claim_block_deletion_T ct s x M u t t' ℓ ρ D i,
      ∑ a' ∈ claim_block_deletion_T ct s x M u t t' ℓ ρ D i,
        claim_block_deletion_π ct s x M u t t' ℓ ρ D i a *
          claim_block_deletion_π ct s x M u t t' ℓ ρ D i a' *
          (if (((⌊(ct.b : ℝ) ^ ct.lexp ℓ * ((claim_block_deletion_a ct s x M u t t'
              (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / (ct.b : ℝ) ^ ct.B)⌋ : ℤ) :
                ZMod (ct.b ^ ct.lexp ℓ)) = k) then 1 else 0)
      ≤ (9 + 34 * ct.b) * (ct.L ℓ : ℝ) ^ ρ / (ct.L ℓ : ℝ) := by
  have hb1 : (1 : ℝ) < ct.b := by exact_mod_cast (by omega : 1 < ct.b)
  have hY0 : (0 : ℝ) < ct.Y := lt_of_lt_of_le (by positivity) hY16
  have hY1 : (1 : ℝ) ≤ ct.Y := le_trans (by norm_num) hY16
  have hJ1 : 1 ≤ ct.J := by
    have : 1 ≤ ct.Y := by exact_mod_cast hY1
    exact Nat.sqrt_pos.2 (by omega)
  obtain ⟨V0, hV0⟩ : ∃ V0 : ℕ, V0 = ct.b ^ ct.v0 ℓ := ⟨_, rfl⟩
  have hV01 : 1 ≤ V0 := by rw [hV0]; exact Nat.one_le_pow _ _ (by omega)
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = (ct.J - 1) / V0 + 1 := ⟨_, rfl⟩
  have hS1 : 1 ≤ S := by rw [hS]; exact Nat.le_add_left 1 _
  -- the draw set
  have hfilt : (Finset.range ct.J).filter (fun τ => ct.b ^ ct.v0 ℓ ∣ τ) =
      (Finset.range S).image (fun q => V0 * q) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hτ, q, rfl⟩
      refine ⟨q, ?_, by rw [hV0]⟩
      have : q ≤ (ct.J - 1) / V0 :=
        (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm, hV0]; omega)
      omega
    · rintro ⟨q, hq, rfl⟩
      refine ⟨?_, by rw [hV0]; exact dvd_mul_right _ _⟩
      have : q ≤ (ct.J - 1) / V0 := by omega
      have h2 := (Nat.le_div_iff_mul_le (by omega)).1 this
      rw [mul_comm] at h2
      show V0 * q < ct.J
      omega
  have hTi : claim_block_deletion_T ct s x M u t t' ℓ ρ D i =
      (Finset.range S).image (fun q : ℕ => ((V0 * q : ℕ) : ℤ)) := by
    unfold claim_block_deletion_T; rw [hcase]
    simp only [claim_block_deletion_Tstep, if_pos h0]
    rw [hfilt, Finset.image_image]; rfl
  have hinjV : Function.Injective (fun q : ℕ => ((V0 * q : ℕ) : ℤ)) := by
    intro q q' h; simp only [Nat.cast_mul] at h
    have := mul_left_cancel₀ (show ((V0 : ℕ) : ℤ) ≠ 0 by exact_mod_cast (show V0 ≠ 0 by omega)) h
    exact_mod_cast this
  have hcardT : (claim_block_deletion_T ct s x M u t t' ℓ ρ D i).card = S := by
    rw [hTi, Finset.card_image_of_injective _ hinjV, Finset.card_range]
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (claim_block_deletion_a ct s x M u t t' (fun _ => false) : ℝ) /
      (ct.b : ℝ) ^ ct.B := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hL1 : 1 ≤ ct.L ℓ := Nat.one_le_pow _ _ (by omega)
  -- tests: the second test of (9)
  have htest : ∀ h : ℕ, 1 ≤ h → h ≤ ct.L ℓ ^ 100 → δ ≤ dist1 ((h : ℝ) * (β * V0)) := by
    intro h h1 h2
    have hLc : (1 : ℤ) ≤ (ct.L ℓ : ℤ) ^ 100 := one_le_pow₀ (by exact_mod_cast hL1)
    have h9 := hp (h : ℤ) 1 (by simp; omega) (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h2)
      (by norm_num) (by simpa using hLc) ct.B hBE (fun _ => false)
    have := h9.2.1
    rw [Int.cast_natCast] at this
    have e : (h : ℝ) * (β * V0) = (h : ℝ) * (ct.b : ℝ) ^ ct.v0 ℓ *
        ((claim_block_deletion_a ct s x M u t t' (fun _ => false) : ℤ) : ℝ) / (ct.b : ℝ) ^ ct.B := by
      rw [hβ, hV0]; push_cast; ring
    rw [e, hδ]; exact this
  have hfree := claim_block_deletion_step_free (ct.b ^ ct.lexp ℓ) S (ct.L ℓ ^ 100) hL1 hS1 (β * V0) δ hδ0 htest k
  have hinj : Function.Injective (fun τ : ℕ => (τ : ℤ)) := Nat.cast_injective
  have hπ : ∀ q'' ∈ Finset.range S, claim_block_deletion_π ct s x M u t t' ℓ ρ D i ((V0 * q'' : ℕ) : ℤ)
      = (S : ℝ)⁻¹ := by
    intro q'' hq''
    unfold claim_block_deletion_π
    rw [if_pos (by rw [hTi]; exact Finset.mem_image_of_mem _ hq''), hcardT]
  have hlhs : ∑ a ∈ claim_block_deletion_T ct s x M u t t' ℓ ρ D i,
      ∑ a' ∈ claim_block_deletion_T ct s x M u t t' ℓ ρ D i,
        claim_block_deletion_π ct s x M u t t' ℓ ρ D i a *
          claim_block_deletion_π ct s x M u t t' ℓ ρ D i a' *
          (if (((⌊(ct.b : ℝ) ^ ct.lexp ℓ * ((claim_block_deletion_a ct s x M u t t'
              (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / (ct.b : ℝ) ^ ct.B)⌋ : ℤ) :
                ZMod (ct.b ^ ct.lexp ℓ)) = k) then 1 else 0)
      = ∑ q ∈ Finset.range S, ∑ q' ∈ Finset.range S, (S : ℝ)⁻¹ * (S : ℝ)⁻¹ *
          (if (((⌊((ct.b ^ ct.lexp ℓ : ℕ) : ℝ) * ((β * V0) * ((((q : ℕ) : ℤ) - ((q' : ℕ) : ℤ) : ℤ) : ℝ))⌋ : ℤ) :
            ZMod (ct.b ^ ct.lexp ℓ)) = k) then 1 else 0) := by
    rw [hTi]
    simp only [Finset.sum_image (fun a _ b _ h => hinjV h)]
    refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun q' hq' => ?_
    rw [hπ q hq, hπ q' hq']
    congr 4
    rw [hβ]; push_cast; ring
  have hrhs : ∑ a ∈ (Finset.range S).image (fun τ : ℕ => (τ : ℤ)), ∑ a' ∈ (Finset.range S).image (fun τ : ℕ => (τ : ℤ)),
          (((Finset.range S).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ *
            (((Finset.range S).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ *
            (if (((⌊((ct.b ^ ct.lexp ℓ : ℕ) : ℝ) * ((β * V0) * ((a - a' : ℤ) : ℝ))⌋ : ℤ) : ZMod (ct.b ^ ct.lexp ℓ)) = k)
              then 1 else 0)
      = ∑ q ∈ Finset.range S, ∑ q' ∈ Finset.range S, (S : ℝ)⁻¹ * (S : ℝ)⁻¹ *
          (if (((⌊((ct.b ^ ct.lexp ℓ : ℕ) : ℝ) * ((β * V0) * ((((q : ℕ) : ℤ) - ((q' : ℕ) : ℤ) : ℤ) : ℝ))⌋ : ℤ) :
            ZMod (ct.b ^ ct.lexp ℓ)) = k) then 1 else 0) := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    simp only [Finset.sum_image (fun a _ b _ h => hinj h)]
  rw [hlhs, ← hrhs]
  refine hfree.trans ?_
  -- asymptotics
  obtain ⟨Lr, hLrdef⟩ : ∃ Lr : ℝ, Lr = ((ct.b ^ ct.lexp ℓ : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [show ((ct.L ℓ : ℕ) : ℝ) = ((ct.b ^ ct.lexp ℓ : ℕ) : ℝ) from rfl, ← hLrdef]
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLrdef]; exact_mod_cast hL1
  have hLr0 : (0 : ℝ) < Lr := by linarith
  have hlog : 0 ≤ Real.logb ct.b ct.Y := Real.logb_nonneg hb1 hY1
  have hLYl : Lr ≤ (ct.Y : ℝ) ^ ℓ := by
    rw [hLrdef]; unfold Ctx.lexp; push_cast
    rw [← Real.rpow_natCast]
    calc (ct.b : ℝ) ^ ((⌊ℓ * Real.logb (ct.b : ℝ) ct.Y⌋₊ : ℕ) : ℝ)
        ≤ (ct.b : ℝ) ^ (ℓ * Real.logb ct.b ct.Y) :=
          Real.rpow_le_rpow_of_exponent_le hb1.le (Nat.floor_le (by positivity))
      _ = (ct.Y : ℝ) ^ ℓ := by
          rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1.ne' hY0]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (ct.Y : ℝ) ^ (1 / 16 : ℝ) := ⟨_, rfl⟩
  have hr2 : 2 ≤ r := by
    have : (2 : ℝ) = ((2 : ℝ) ^ (16 : ℝ)) ^ (1 / 16 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [this, hr]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hY16) (by norm_num)
  have hr0 : 0 < r := by linarith
  have hYr : (ct.Y : ℝ) = r ^ 16 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hδr : δ = (r ^ 4)⁻¹ := by
    rw [hδ, hYr, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    have e : ((16 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -((4 : ℕ) : ℝ) := by norm_num
    rw [e, Real.rpow_neg hr0.le, Real.rpow_natCast]
  have hJr : r ^ 8 / 2 ≤ (ct.J : ℝ) := by
    have hs : Real.sqrt (ct.Y : ℝ) = r ^ 8 := by
      rw [hYr, show r ^ 16 = (r ^ 8) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have h1 : r ^ 8 < (ct.J : ℝ) + 1 := by
      have := Real.real_sqrt_lt_nat_sqrt_succ (a := ct.Y)
      rw [hs] at this
      exact_mod_cast this
    have : (2 : ℝ) ≤ r ^ 8 := le_trans hr2 (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  -- `V0 ≤ b r`
  have hV0r : (V0 : ℝ) ≤ ct.b * r := by
    obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌈(0.01 : ℝ) * Real.logb ct.b ct.Y⌉₊ := ⟨_, rfl⟩
    have hcr : (c : ℝ) < 0.01 * Real.logb ct.b ct.Y + 1 := by rw [hc]; exact Nat.ceil_lt_add_one (by positivity)
    have hlr : (ct.lexp ℓ : ℝ) ≤ 0.01 * Real.logb ct.b ct.Y := by
      show ((⌊ℓ * Real.logb ct.b ct.Y⌋₊ : ℕ) : ℝ) ≤ 0.01 * Real.logb ct.b ct.Y
      exact (Nat.floor_le (by positivity)).trans (by nlinarith)
    have hres : (((ct.B : ℤ) - c) % (ct.lexp ℓ : ℤ)).toNat < ct.lexp ℓ := by
      have h1 := Int.emod_lt_of_pos ((ct.B : ℤ) - c) (show (0 : ℤ) < ct.lexp ℓ by exact_mod_cast hl1)
      have h2 := Int.emod_nonneg ((ct.B : ℤ) - c) (show (ct.lexp ℓ : ℤ) ≠ 0 by exact_mod_cast (by omega))
      omega
    have hv0 : (ct.v0 ℓ : ℝ) ≤ 0.02 * Real.logb ct.b ct.Y + 1 := by
      have : ct.v0 ℓ = c + (((ct.B : ℤ) - c) % (ct.lexp ℓ : ℤ)).toNat := by rw [hc]; rfl
      rw [this]; push_cast
      have : ((((ct.B : ℤ) - c) % (ct.lexp ℓ : ℤ)).toNat : ℝ) ≤ ct.lexp ℓ := by exact_mod_cast hres.le
      linarith
    have hY02 : (ct.Y : ℝ) ^ (0.02 : ℝ) ≤ r := by
      rw [hr]; exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have hpow : (ct.b : ℝ) ^ (0.02 * Real.logb ct.b ct.Y + 1) = ct.b * (ct.Y : ℝ) ^ (0.02 : ℝ) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one,
        show (0.02 : ℝ) * Real.logb ct.b ct.Y = Real.logb ct.b ct.Y * 0.02 by ring,
        Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1.ne' hY0, mul_comm]
    calc (V0 : ℝ) = (ct.b : ℝ) ^ ((ct.v0 ℓ : ℕ) : ℝ) := by rw [hV0, Real.rpow_natCast]; push_cast; ring
      _ ≤ (ct.b : ℝ) ^ (0.02 * Real.logb ct.b ct.Y + 1) := Real.rpow_le_rpow_of_exponent_le hb1.le hv0
      _ = ct.b * (ct.Y : ℝ) ^ (0.02 : ℝ) := hpow
      _ ≤ ct.b * r := mul_le_mul_of_nonneg_left hY02 (by positivity)
  have hb0 : (0 : ℝ) < ct.b := by linarith
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS1
  have hSr : r ^ 7 / (2 * ct.b) ≤ (S : ℝ) := by
    have hSV : ct.J ≤ S * V0 := by
      have h1 := Nat.lt_div_mul_add (a := ct.J - 1) (show 0 < V0 by omega)
      rw [hS, Nat.add_mul, one_mul]; omega
    have hSVr : (ct.J : ℝ) ≤ S * V0 := by exact_mod_cast hSV
    have h2 : (S : ℝ) * V0 ≤ S * (ct.b * r) := mul_le_mul_of_nonneg_left hV0r hS0.le
    rw [div_le_iff₀ (by positivity)]
    have h3 : r ^ 7 * (2 * ct.b) / (2 * ct.b) = r ^ 7 := by field_simp
    have h4 : r ^ 8 / 2 ≤ S * (ct.b * r) := by linarith
    nlinarith
  have hlogH : 1 + Real.log ((ct.L ℓ ^ 100 : ℕ) : ℝ) ≤ 17 * r := by
    rw [show ((ct.L ℓ ^ 100 : ℕ) : ℝ) = Lr ^ 100 by rw [hLrdef]; unfold Ctx.L; push_cast; ring,
      Real.log_pow]
    have h1 : Real.log Lr ≤ ℓ * Real.log ct.Y := by
      have := Real.log_le_log hLr0 hLYl
      rwa [Real.log_rpow hY0] at this
    have h2 : Real.log ct.Y ≤ 16 * r := by
      have := Real.log_le_rpow_div hY0.le (show (0 : ℝ) < 1 / 16 by norm_num)
      rw [hr]; linarith [show (ct.Y : ℝ) ^ (1 / 16 : ℝ) / (1 / 16) = 16 * (ct.Y : ℝ) ^ (1 / 16 : ℝ) by ring]
    have h3 : 0 ≤ Real.log ct.Y := Real.log_nonneg hY1
    have h4 : ℓ * Real.log ct.Y ≤ (1 / 100) * Real.log ct.Y := mul_le_mul_of_nonneg_right hℓ h3
    push_cast
    linarith
  have hLr2 : Lr ≤ r ^ 2 := by
    calc Lr ≤ (ct.Y : ℝ) ^ ℓ := hLYl
      _ ≤ (ct.Y : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
      _ = r ^ 2 := by rw [hYr, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
  have hlogpos : 0 ≤ Real.log ((ct.L ℓ ^ 100 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have t2 : 8 / (((ct.L ℓ ^ 100 : ℕ) : ℝ) + 1) ≤ 8 / Lr := by
    apply div_le_div_of_nonneg_left (by norm_num) hLr0
    have : Lr ≤ Lr ^ 100 := le_self_pow₀ hLr1 (by norm_num)
    have e : (((ct.L ℓ ^ 100 : ℕ) : ℝ)) = Lr ^ 100 := by rw [hLrdef]; unfold Ctx.L; push_cast; ring
    rw [e]; linarith
  have t3 : (1 + Real.log ((ct.L ℓ ^ 100 : ℕ) : ℝ)) / (S * δ) ≤ 34 * ct.b / Lr := by
    rw [hδr, div_le_div_iff₀ (by positivity) hLr0]
    have e : r ^ 3 / (2 * ct.b) ≤ (S : ℝ) * (r ^ 4)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have : r ^ 3 / (2 * ct.b) * r ^ 4 = r ^ 7 / (2 * ct.b) := by ring
      rw [this]; exact hSr
    have h1 : (1 + Real.log ((ct.L ℓ ^ 100 : ℕ) : ℝ)) * Lr ≤ 17 * r * r ^ 2 :=
      mul_le_mul hlogH hLr2 hLr0.le (by positivity)
    have h2 : 34 * (ct.b : ℝ) * (r ^ 3 / (2 * ct.b)) = 17 * r * r ^ 2 := by field_simp; ring
    have h3 : 34 * (ct.b : ℝ) * (r ^ 3 / (2 * ct.b)) ≤ 34 * ct.b * ((S : ℝ) * (r ^ 4)⁻¹) :=
      mul_le_mul_of_nonneg_left e (by positivity)
    linarith
  have hρL : (1 : ℝ) ≤ Lr ^ ρ := Real.one_le_rpow hLr1 hρ.le
  calc 1 / Lr + 8 / (((ct.L ℓ ^ 100 : ℕ) : ℝ) + 1) + (1 + Real.log ((ct.L ℓ ^ 100 : ℕ) : ℝ)) / (S * δ)
      ≤ 1 / Lr + 8 / Lr + 34 * ct.b / Lr := by linarith
    _ = (9 + 34 * ct.b) / Lr := by ring
    _ ≤ (9 + 34 * ct.b) * Lr ^ ρ / Lr := by
        apply div_le_div_of_nonneg_right _ hLr0.le
        exact le_mul_of_one_le_right (by positivity) hρL

/-- (PROVED) average over two independent uniform draws from `T`, from a count bound for each
second draw. -/
theorem claim_block_deletion_avg_count (T : Finset ℤ) (π : ℤ → ℝ)
    (hπ : ∀ a ∈ T, π a = (T.card : ℝ)⁻¹) (f : ℤ → ℤ → ℝ) (hf : ∀ a a', 0 ≤ f a a') (Bd : ℝ)
    (hB : 0 ≤ Bd) (hcount : ∀ a' ∈ T, ∑ a ∈ T, f a a' ≤ Bd * T.card) :
    ∑ a ∈ T, ∑ a' ∈ T, π a * π a' * f a a' ≤ Bd := by
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · rw [Finset.card_eq_zero.1 h0]; simp [hB]
  have hT : (0 : ℝ) < T.card := by exact_mod_cast hpos
  calc ∑ a ∈ T, ∑ a' ∈ T, π a * π a' * f a a'
      = ((T.card : ℝ)⁻¹ * (T.card : ℝ)⁻¹) * ∑ a' ∈ T, ∑ a ∈ T, f a a' := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' ha' => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [hπ a ha, hπ a' ha']
    _ ≤ ((T.card : ℝ)⁻¹ * (T.card : ℝ)⁻¹) * ∑ _a' ∈ T, Bd * T.card :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcount) (by positivity)
    _ = Bd := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp

/-- (PROVED) the Fejér kernel is large near `0`: `K_H(θ) ≥ (H+1)/4` for `|θ| ≤ 1/(6H)`. -/
theorem claim_block_deletion_K_lower (H : ℕ) (hH : 1 ≤ H) (θ : ℝ) (hθ : |θ| ≤ 1 / (6 * H)) :
    ((H : ℝ) + 1) / 4 ≤ DigitSums.ErdosTuran.K H θ := by
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hre : ∀ j ∈ Finset.range (H + 1), (1 : ℝ) / 2 ≤ (DigitSums.ErdosTuran.e (j * θ)).re := by
    intro j hj
    have hjH : (j : ℝ) ≤ H := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    unfold DigitSums.ErdosTuran.e
    rw [show Complex.I * ((2 * Real.pi * (j * θ) : ℝ) : ℂ) = ((2 * Real.pi * (j * θ) : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I_re, ← Real.cos_abs]
    have hb : |2 * Real.pi * (j * θ)| ≤ Real.pi / 3 := by
      rw [abs_mul (2 * Real.pi), abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        abs_mul (j : ℝ) θ, abs_of_nonneg (by positivity : (0 : ℝ) ≤ j)]
      have h1 : (j : ℝ) * |θ| ≤ H * (1 / (6 * H)) :=
        mul_le_mul hjH hθ (abs_nonneg _) (by positivity)
      have h2 : (H : ℝ) * (1 / (6 * H)) = 1 / 6 := by field_simp
      have hpi := Real.pi_pos
      nlinarith
    calc (1 : ℝ) / 2 = Real.cos (Real.pi / 3) := by rw [Real.cos_pi_div_three]
      _ ≤ Real.cos |2 * Real.pi * (j * θ)| :=
          Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hb
  have hsum : ((H : ℝ) + 1) / 2 ≤ ‖∑ j ∈ Finset.range (H + 1), DigitSums.ErdosTuran.e (j * θ)‖ := by
    calc ((H : ℝ) + 1) / 2 = ∑ _j ∈ Finset.range (H + 1), (1 : ℝ) / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ j ∈ Finset.range (H + 1), (DigitSums.ErdosTuran.e (j * θ)).re := Finset.sum_le_sum hre
      _ = (∑ j ∈ Finset.range (H + 1), DigitSums.ErdosTuran.e (j * θ)).re := by rw [Complex.re_sum]
      _ ≤ _ := Complex.re_le_norm _
  unfold DigitSums.ErdosTuran.K
  rw [le_div_iff₀ (by positivity)]
  have h0 : (0 : ℝ) ≤ ((H : ℝ) + 1) / 2 := by positivity
  have := pow_le_pow_left₀ h0 hsum 2
  push_cast
  nlinarith

/-- (PROVED) geometric sum along `a < J` with frequency `θ`: `≤ J`, and `≤ 1/(2δ)` when `‖θ‖ ≥ δ > 0`. -/
theorem claim_block_deletion_geom (J : ℕ) (θ φ : ℝ) :
    ‖∑ a ∈ Finset.range J, DigitSums.ErdosTuran.e ((a : ℝ) * θ + φ)‖ ≤ J ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ dist1 θ →
        ‖∑ a ∈ Finset.range J, DigitSums.ErdosTuran.e ((a : ℝ) * θ + φ)‖ ≤ 1 / (2 * δ) := by
  constructor
  · refine (norm_sum_le _ _).trans ?_
    simp [DigitSums.ErdosTuran.norm_e]
  · intro δ hδ hd
    have e1 : ∑ a ∈ Finset.range J, DigitSums.ErdosTuran.e ((a : ℝ) * θ + φ) =
        DigitSums.ErdosTuran.e φ * ∑ a ∈ Finset.range J, DigitSums.ErdosTuran.e ((a : ℝ) * (θ - round θ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← DigitSums.ErdosTuran.e_add,
        show (a : ℝ) * θ + φ = (φ + (a : ℝ) * (θ - round θ)) + ((a * round θ : ℤ) : ℝ) by push_cast; ring,
        DigitSums.ErdosTuran.e_add_int]
    rw [e1, norm_mul, DigitSums.ErdosTuran.norm_e, one_mul]
    have hpos : 0 < |θ - round θ| := lt_of_lt_of_le hδ hd
    refine (DigitSums.ErdosTuran.norm_geom_le' (abs_sub_round θ) (abs_pos.1 hpos) J).trans ?_
    exact one_div_le_one_div_of_le (by positivity) (by unfold dist1 at hd; linarith)

/-- (PROVED) the double Fejér sum: `Σ_{a<J} K_{H₁}(aξ₁) K_{H₂}(aξ₂ - c')` is at most
`|S₀| J + (H₁+1)(H₂+1)/(2δ)` when every frequency of the box outside `S₀` is `δ`-tested. -/
theorem claim_block_deletion_KK_sum (J H₁ H₂ : ℕ) (ξ₁ ξ₂ c' δ : ℝ) (hδ : 0 < δ) (S₀ : Finset (ℤ × ℤ))
    (htest : ∀ h₁ h₂ : ℤ, |h₁| ≤ (H₁ : ℤ) → |h₂| ≤ (H₂ : ℤ) → (h₁, h₂) ∉ S₀ →
      δ ≤ dist1 (h₁ * ξ₁ + h₂ * ξ₂)) :
    ∑ a ∈ Finset.range J, DigitSums.ErdosTuran.K H₁ ((a : ℝ) * ξ₁) * DigitSums.ErdosTuran.K H₂ ((a : ℝ) * ξ₂ - c')
      ≤ S₀.card * J + ((H₁ : ℝ) + 1) * ((H₂ : ℝ) + 1) / (2 * δ) := by
  set R₁ := Finset.range (H₁ + 1) ×ˢ Finset.range (H₁ + 1) with hR₁
  set R₂ := Finset.range (H₂ + 1) ×ˢ Finset.range (H₂ + 1) with hR₂
  set Q := R₁ ×ˢ R₂ with hQ
  set hz : ((ℕ × ℕ) × (ℕ × ℕ)) → ℤ × ℤ := fun z =>
    (((z.1.1 : ℤ) - z.1.2), ((z.2.1 : ℤ) - z.2.2)) with hhz
  set E : ℕ → ((ℕ × ℕ) × (ℕ × ℕ)) → ℂ := fun a z => DigitSums.ErdosTuran.e
    ((a : ℝ) * (((hz z).1 : ℝ) * ξ₁ + ((hz z).2 : ℝ) * ξ₂) + (-(((hz z).2 : ℝ) * c'))) with hE
  set c₁₂ : ℂ := (1 / ((H₁ : ℂ) + 1)) * (1 / ((H₂ : ℂ) + 1)) with hc
  have hpt : ∀ a : ℕ, ((DigitSums.ErdosTuran.K H₁ ((a : ℝ) * ξ₁) *
      DigitSums.ErdosTuran.K H₂ ((a : ℝ) * ξ₂ - c') : ℝ) : ℂ) = c₁₂ * ∑ z ∈ Q, E a z := by
    intro a
    rw [Complex.ofReal_mul, DigitSums.ErdosTuran.K_expand, DigitSums.ErdosTuran.K_expand, hc]
    simp only [hQ, hR₁, hR₂, Finset.sum_product]
    rw [mul_mul_mul_comm]
    refine congrArg₂ (fun u v => u * v) rfl ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k' _ => ?_
    simp only [hE, hhz]
    rw [← DigitSums.ErdosTuran.e_add]
    congr 1
    push_cast; ring
  have hbound : ∀ z ∈ Q, ‖∑ a ∈ Finset.range J, E a z‖ ≤
      (if hz z ∈ S₀ then (J : ℝ) else 0) + 1 / (2 * δ) := by
    intro z hzQ
    obtain ⟨hJ, hδb⟩ := claim_block_deletion_geom J (((hz z).1 : ℝ) * ξ₁ + ((hz z).2 : ℝ) * ξ₂)
      (-(((hz z).2 : ℝ) * c'))
    by_cases hin : hz z ∈ S₀
    · rw [if_pos hin]; have : (0 : ℝ) ≤ 1 / (2 * δ) := by positivity
      linarith
    · rw [if_neg hin, zero_add]
      refine hδb δ hδ (htest _ _ ?_ ?_ hin)
      · simp only [hQ, hR₁, hR₂, Finset.mem_product, Finset.mem_range] at hzQ
        simp only [hhz]; rw [abs_le]; constructor <;> omega
      · simp only [hQ, hR₁, hR₂, Finset.mem_product, Finset.mem_range] at hzQ
        simp only [hhz]; rw [abs_le]; constructor <;> omega
  -- count of the exceptional frequency quadruples
  have hcnt : ((Q.filter (fun z => hz z ∈ S₀)).card : ℝ) ≤ ((H₁ : ℝ) + 1) * ((H₂ : ℝ) + 1) * S₀.card := by
    have h1 : (Q.filter (fun z => hz z ∈ S₀)).card ≤
        ((Finset.range (H₁ + 1) ×ˢ Finset.range (H₂ + 1)) ×ˢ S₀).card := by
      refine Finset.card_le_card_of_injOn (fun z => ((z.1.1, z.2.1), hz z)) ?_ ?_
      · intro z hzf
        obtain ⟨hzQ, hzS⟩ := Finset.mem_filter.1 hzf
        simp only [hQ, hR₁, hR₂, Finset.mem_product, Finset.mem_range] at hzQ
        refine Finset.mem_coe.2 ?_
        show ((z.1.1, z.2.1), hz z) ∈ _
        rw [Finset.mem_product, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨⟨hzQ.1.1, hzQ.2.1⟩, hzS⟩
      · intro z _ z' _ hzz
        simp only [Prod.mk.injEq, hhz] at hzz
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hzz
        ext <;> omega
    rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range] at h1
    exact_mod_cast h1
  have hQc : (Q.card : ℝ) = (((H₁ : ℝ) + 1) * ((H₂ : ℝ) + 1)) ^ 2 := by
    rw [hQ, hR₁, hR₂]; simp [Finset.card_product]
    try ring
  have hc12 : ‖c₁₂‖ = 1 / (((H₁ : ℝ) + 1) * ((H₂ : ℝ) + 1)) := by
    rw [hc, norm_mul]
    have a1 : ‖(1 : ℂ) / ((H₁ : ℂ) + 1)‖ = 1 / ((H₁ : ℝ) + 1) := by
      rw [norm_div, norm_one]; congr 1; exact_mod_cast Complex.norm_natCast (H₁ + 1)
    have a2 : ‖(1 : ℂ) / ((H₂ : ℂ) + 1)‖ = 1 / ((H₂ : ℝ) + 1) := by
      rw [norm_div, norm_one]; congr 1; exact_mod_cast Complex.norm_natCast (H₂ + 1)
    rw [a1, a2]; field_simp
  have hnn : 0 ≤ ∑ a ∈ Finset.range J, DigitSums.ErdosTuran.K H₁ ((a : ℝ) * ξ₁) *
      DigitSums.ErdosTuran.K H₂ ((a : ℝ) * ξ₂ - c') :=
    Finset.sum_nonneg fun a _ => mul_nonneg (DigitSums.ErdosTuran.K_nonneg _ _)
      (DigitSums.ErdosTuran.K_nonneg _ _)
  have hH : (0 : ℝ) < ((H₁ : ℝ) + 1) * ((H₂ : ℝ) + 1) := by positivity
  calc ∑ a ∈ Finset.range J, DigitSums.ErdosTuran.K H₁ ((a : ℝ) * ξ₁) *
        DigitSums.ErdosTuran.K H₂ ((a : ℝ) * ξ₂ - c')
      = ‖((∑ a ∈ Finset.range J, DigitSums.ErdosTuran.K H₁ ((a : ℝ) * ξ₁) *
        DigitSums.ErdosTuran.K H₂ ((a : ℝ) * ξ₂ - c') : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    _ = ‖c₁₂ * ∑ z ∈ Q, ∑ a ∈ Finset.range J, E a z‖ := by
        push_cast
        rw [Finset.sum_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← hpt a]; push_cast; rfl
    _ ≤ ‖c₁₂‖ * ∑ z ∈ Q, ((if hz z ∈ S₀ then (J : ℝ) else 0) + 1 / (2 * δ)) := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hbound))
          (norm_nonneg _)
    _ = ‖c₁₂‖ * ((Q.filter (fun z => hz z ∈ S₀)).card * J + Q.card * (1 / (2 * δ))) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ ‖c₁₂‖ * ((((H₁ : ℝ) + 1) * ((H₂ : ℝ) + 1) * S₀.card) * J + Q.card * (1 / (2 * δ))) := by
        gcongr
    _ = S₀.card * J + ((H₁ : ℝ) + 1) * ((H₂ : ℝ) + 1) / (2 * δ) := by
        rw [hc12, hQc]; field_simp
        try ring

/-- (d2-core) PROVED, generic and classical (two-dimensional Fejér majorant): if every frequency
`(h₁, h₂) ≠ 0` in the box `|h₁| ≤ H₁ = ⌊1/(6ε)⌋`, `|h₂| ≤ H₂ = ⌊1/(3w)⌋` outside an exceptional set
`Ex` satisfies `‖h₁ξ₁ + h₂ξ₂‖ ≥ δ`, then `#{a < J : ‖aξ₁‖ ≤ ε, {aξ₂ - c} < w}` is at most
`16 J (1 + |Ex|)/((H₁+1)(H₂+1)) + 8/δ`. Proof route: `1_{‖θ‖ ≤ ε} ≤ 4K_{H₁}(θ)/(H₁+1)` (Fejér kernel
`K_H ≥ (H+1)/4` on `|θ| ≤ 1/(6H)`, as `cos(2πjθ) ≥ 1/2`), same for the arc of length `w` about its
centre; expand both kernels in characters (coefficients `≤ 4/(H+1)`, total mass `4`); the zero and
exceptional frequencies contribute `≤ J` each, the others `≤ 1/(2δ)` by geometric summation. -/
theorem claim_block_deletion_fejer2 (J : ℕ) (ξ₁ ξ₂ c ε w δ : ℝ) (hε : 0 < ε) (hε6 : ε ≤ 1 / 6)
    (hw : 0 < w) (hw3 : w ≤ 1 / 3) (hδ : 0 < δ) (Ex : Finset (ℤ × ℤ))
    (htest : ∀ h₁ h₂ : ℤ, |h₁| ≤ (⌊1 / (6 * ε)⌋₊ : ℤ) → |h₂| ≤ (⌊1 / (3 * w)⌋₊ : ℤ) →
      (h₁, h₂) ≠ (0, 0) → (h₁, h₂) ∉ Ex → δ ≤ dist1 (h₁ * ξ₁ + h₂ * ξ₂)) :
    (((Finset.range J).filter (fun a : ℕ =>
        dist1 ((a : ℝ) * ξ₁) ≤ ε ∧ Int.fract ((a : ℝ) * ξ₂ - c) < w)).card : ℝ)
      ≤ 16 * J * (1 + Ex.card) / (((⌊1 / (6 * ε)⌋₊ : ℝ) + 1) * ((⌊1 / (3 * w)⌋₊ : ℝ) + 1)) + 8 / δ := by
  set H₁ : ℕ := ⌊1 / (6 * ε)⌋₊ with hH₁
  set H₂ : ℕ := ⌊1 / (3 * w)⌋₊ with hH₂
  have hH₁1 : 1 ≤ H₁ := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ (by positivity)]; linarith)
  have hH₂1 : 1 ≤ H₂ := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ (by positivity)]; linarith)
  have hH₁r : (1 : ℝ) ≤ H₁ := by exact_mod_cast hH₁1
  have hH₂r : (1 : ℝ) ≤ H₂ := by exact_mod_cast hH₂1
  have hH₁le : (H₁ : ℝ) ≤ 1 / (6 * ε) := Nat.floor_le (by positivity)
  have hH₂le : (H₂ : ℝ) ≤ 1 / (3 * w) := Nat.floor_le (by positivity)
  have hε1 : ε ≤ 1 / (6 * H₁) := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hH₁le; linarith
  have hw1 : w / 2 ≤ 1 / (6 * H₂) := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hH₂le; linarith
  set c' : ℝ := c + w / 2 with hc'
  have hP : (0 : ℝ) < ((H₁ : ℝ) + 1) * ((H₂ : ℝ) + 1) := by positivity
  -- the majorant on the counted set
  have hmaj : ∀ a ∈ (Finset.range J).filter (fun a : ℕ =>
        dist1 ((a : ℝ) * ξ₁) ≤ ε ∧ Int.fract ((a : ℝ) * ξ₂ - c) < w),
      (1 : ℝ) ≤ 16 / (((H₁ : ℝ) + 1) * ((H₂ : ℝ) + 1)) *
        (DigitSums.ErdosTuran.K H₁ ((a : ℝ) * ξ₁) * DigitSums.ErdosTuran.K H₂ ((a : ℝ) * ξ₂ - c')) := by
    intro a ha
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.1 ha
    have hK1 : ((H₁ : ℝ) + 1) / 4 ≤ DigitSums.ErdosTuran.K H₁ ((a : ℝ) * ξ₁) := by
      have := claim_block_deletion_K_lower H₁ hH₁1 ((a : ℝ) * ξ₁ - round ((a : ℝ) * ξ₁))
        (le_trans h1 hε1)
      rwa [← DigitSums.ErdosTuran.K_add_int H₁ _ (round ((a : ℝ) * ξ₁)), sub_add_cancel] at this
    have hK2 : ((H₂ : ℝ) + 1) / 4 ≤ DigitSums.ErdosTuran.K H₂ ((a : ℝ) * ξ₂ - c') := by
      set f := Int.fract ((a : ℝ) * ξ₂ - c) with hf
      have hf0 : 0 ≤ f := Int.fract_nonneg _
      have hθ : |f - w / 2| ≤ 1 / (6 * H₂) := by
        rw [abs_le]; constructor <;> linarith
      have := claim_block_deletion_K_lower H₂ hH₂1 (f - w / 2) hθ
      rwa [← DigitSums.ErdosTuran.K_add_int H₂ _ (⌊(a : ℝ) * ξ₂ - c⌋),
        show f - w / 2 + (⌊(a : ℝ) * ξ₂ - c⌋ : ℝ) = (a : ℝ) * ξ₂ - c' by
          rw [hf, hc', Int.fract]; ring] at this
    have hprod : ((H₁ : ℝ) + 1) / 4 * (((H₂ : ℝ) + 1) / 4) ≤
        DigitSums.ErdosTuran.K H₁ ((a : ℝ) * ξ₁) * DigitSums.ErdosTuran.K H₂ ((a : ℝ) * ξ₂ - c') :=
      mul_le_mul hK1 hK2 (by positivity) (DigitSums.ErdosTuran.K_nonneg _ _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hP]
    nlinarith
  -- tested frequencies
  set S₀ := insert ((0 : ℤ), (0 : ℤ)) Ex with hS₀
  have htest' : ∀ h₁ h₂ : ℤ, |h₁| ≤ (H₁ : ℤ) → |h₂| ≤ (H₂ : ℤ) → (h₁, h₂) ∉ S₀ →
      δ ≤ dist1 (h₁ * ξ₁ + h₂ * ξ₂) := by
    intro h₁ h₂ hh₁ hh₂ hS
    rw [hS₀, Finset.mem_insert, not_or] at hS
    exact htest h₁ h₂ hh₁ hh₂ hS.1 hS.2
  have hKK := claim_block_deletion_KK_sum J H₁ H₂ ξ₁ ξ₂ c' δ hδ S₀ htest'
  have hS₀c : (S₀.card : ℝ) ≤ 1 + Ex.card := by
    have := Finset.card_insert_le ((0 : ℤ), (0 : ℤ)) Ex
    rw [hS₀]; exact_mod_cast (by omega : (insert ((0 : ℤ), (0 : ℤ)) Ex).card ≤ 1 + Ex.card)
  have hnn : ∀ a ∈ Finset.range J, 0 ≤ 16 / (((H₁ : ℝ) + 1) * ((H₂ : ℝ) + 1)) *
      (DigitSums.ErdosTuran.K H₁ ((a : ℝ) * ξ₁) * DigitSums.ErdosTuran.K H₂ ((a : ℝ) * ξ₂ - c')) :=
    fun a _ => mul_nonneg (by positivity) (mul_nonneg (DigitSums.ErdosTuran.K_nonneg _ _)
      (DigitSums.ErdosTuran.K_nonneg _ _))
  calc (((Finset.range J).filter (fun a : ℕ =>
        dist1 ((a : ℝ) * ξ₁) ≤ ε ∧ Int.fract ((a : ℝ) * ξ₂ - c) < w)).card : ℝ)
      = ∑ a ∈ (Finset.range J).filter (fun a : ℕ =>
        dist1 ((a : ℝ) * ξ₁) ≤ ε ∧ Int.fract ((a : ℝ) * ξ₂ - c) < w), (1 : ℝ) := by simp
    _ ≤ ∑ a ∈ (Finset.range J).filter (fun a : ℕ =>
        dist1 ((a : ℝ) * ξ₁) ≤ ε ∧ Int.fract ((a : ℝ) * ξ₂ - c) < w),
          16 / (((H₁ : ℝ) + 1) * ((H₂ : ℝ) + 1)) *
            (DigitSums.ErdosTuran.K H₁ ((a : ℝ) * ξ₁) * DigitSums.ErdosTuran.K H₂ ((a : ℝ) * ξ₂ - c')) :=
        Finset.sum_le_sum hmaj
    _ ≤ ∑ a ∈ Finset.range J, 16 / (((H₁ : ℝ) + 1) * ((H₂ : ℝ) + 1)) *
            (DigitSums.ErdosTuran.K H₁ ((a : ℝ) * ξ₁) * DigitSums.ErdosTuran.K H₂ ((a : ℝ) * ξ₂ - c')) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun a ha _ => hnn a ha)
    _ = 16 / (((H₁ : ℝ) + 1) * ((H₂ : ℝ) + 1)) * ∑ a ∈ Finset.range J,
            DigitSums.ErdosTuran.K H₁ ((a : ℝ) * ξ₁) * DigitSums.ErdosTuran.K H₂ ((a : ℝ) * ξ₂ - c') := by
        rw [Finset.mul_sum]
    _ ≤ 16 / (((H₁ : ℝ) + 1) * ((H₂ : ℝ) + 1)) *
          (S₀.card * J + ((H₁ : ℝ) + 1) * ((H₂ : ℝ) + 1) / (2 * δ)) :=
        mul_le_mul_of_nonneg_left hKK (by positivity)
    _ ≤ 16 / (((H₁ : ℝ) + 1) * ((H₂ : ℝ) + 1)) *
          ((1 + Ex.card) * J + ((H₁ : ℝ) + 1) * ((H₂ : ℝ) + 1) / (2 * δ)) := by
        gcongr
    _ = _ := by field_simp; ring

open scoped Classical in
/-- (PROVED) the frequency tests of a restricted step `(ω, v)`, `v ≠ v0`, from the tests (9): every
frequency `(h₁, h₂) ≠ 0` of the Fejér box is a single or mixed test, except (same corner) the line
`h₁ b^B + h₂ b^v = 0`, which has `≤ 2H₁/L + 1` points when `v > B` and only `(0,0)` when `v < B`. -/
theorem claim_block_deletion_restricted_tests_ct (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (s : Sched ct.H N)
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (ℓ ρ : ℝ) (D : ℕ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1 / 10) (hl1 : 1 ≤ ct.lexp ℓ) (hv0B : ct.v0 ℓ ≤ ct.B)
    (hdvdB : ct.lexp ℓ ∣ ct.B - ct.v0 ℓ) (hBA : ct.B + ct.lexp ℓ ≤ ct.A)
    (hp : ct.pass9 s ℓ x M u t t') (i : Fin (claim_block_deletion_K ct (N := N) ℓ D))
    (p : (Fin N → Bool) × ℕ) (hcase : (claim_block_deletion_steps ct (N := N) ℓ D).get i = some p)
    (hv0 : p.2 ≠ ct.v0 ℓ) :
    ∃ Ex : Finset (ℤ × ℤ), (1 + Ex.card : ℝ) ≤ 7 * (ct.L ℓ : ℝ) ^ ρ ∧
      ∀ h₁ h₂ : ℤ, |h₁| ≤ (⌊1 / (6 * ((ct.L ℓ : ℝ) ^ (-1 - ρ) / 10))⌋₊ : ℤ) →
        |h₂| ≤ (⌊1 / (3 * (1 / (ct.L ℓ : ℝ)))⌋₊ : ℤ) → (h₁, h₂) ≠ (0, 0) → (h₁, h₂) ∉ Ex →
        (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          dist1 (h₁ * ((claim_block_deletion_a ct s x M u t t' p.1 : ℝ) / (ct.b : ℝ) ^ p.2)
            + h₂ * ((claim_block_deletion_a ct s x M u t t' (fun _ => false) : ℝ)
              / (ct.b : ℝ) ^ ct.B)) := by
  -- the block is deleted, so `v` is an endpoint and `(ω, v) ≠ (0, B)`
  have hmem : some p ∈ claim_block_deletion_steps ct (N := N) ℓ D := List.mem_iff_get.2 ⟨i, hcase⟩
  have hpdel : p ∈ claim_block_deletion_del ct (N := N) ℓ := by
    unfold claim_block_deletion_steps at hmem
    rcases List.mem_append.1 hmem with h | h
    · obtain ⟨q, hq, hqp⟩ := List.mem_map.1 h
      rw [Option.some_inj] at hqp; rw [← hqp]; exact Finset.mem_toList.1 hq
    · exact absurd (List.eq_of_mem_replicate h) (by simp)
  obtain ⟨hpE', hnot⟩ := Finset.mem_filter.1 hpdel
  have hvE : p.2 ∈ ct.endpts ℓ := (Finset.mem_product.1 hpE').2
  have hBE : ct.B ∈ ct.endpts ℓ :=
    Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hv0B, hdvdB⟩)
  -- sizes of the box
  have hL2 : 2 ≤ ct.L ℓ := by
    unfold Ctx.L; calc 2 ≤ ct.b := hb
      _ = ct.b ^ 1 := (pow_one _).symm
      _ ≤ ct.b ^ ct.lexp ℓ := Nat.pow_le_pow_right (by omega) hl1
  set Lr : ℝ := (ct.L ℓ : ℝ) with hLr
  have hL2r : (2 : ℝ) ≤ Lr := by rw [hLr]; exact_mod_cast hL2
  have hL0 : (0 : ℝ) < Lr := by linarith
  have hLρ : (1 : ℝ) ≤ Lr ^ ρ := Real.one_le_rpow (by linarith) hρ0.le
  set H₁ : ℕ := ⌊1 / (6 * (Lr ^ (-1 - ρ) / 10))⌋₊ with hH₁
  set H₂ : ℕ := ⌊1 / (3 * (1 / Lr))⌋₊ with hH₂
  have hH₁r : (H₁ : ℝ) ≤ 5 / 3 * Lr ^ (1 + ρ) := by
    refine (Nat.floor_le (by positivity)).trans (le_of_eq ?_)
    rw [show -1 - ρ = -(1 + ρ) by ring, Real.rpow_neg hL0.le]; field_simp; ring
  have hH₁L : (H₁ : ℝ) ≤ 5 / 3 * Lr ^ ρ * Lr := by
    rw [show Lr ^ (1 + ρ) = Lr ^ ρ * Lr by rw [Real.rpow_add hL0, Real.rpow_one, mul_comm]] at hH₁r
    linarith
  have hH₂r : (H₂ : ℝ) ≤ Lr / 3 := by
    refine (Nat.floor_le (by positivity)).trans (le_of_eq ?_); field_simp
  have hpow100 : ∀ z : ℝ, z ≤ 2 * Lr ^ 2 → z ≤ Lr ^ 100 := by
    intro z hz
    have h1 : 2 * Lr ^ 2 ≤ Lr ^ 100 := by
      have : (2 : ℝ) ≤ Lr ^ 98 := le_trans hL2r (le_self_pow₀ (by linarith) (by norm_num))
      calc 2 * Lr ^ 2 ≤ Lr ^ 98 * Lr ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = Lr ^ 100 := by ring
    linarith
  have hρL : Lr ^ ρ ≤ Lr := by
    calc Lr ^ ρ ≤ Lr ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = Lr := Real.rpow_one Lr
  have hH₁100 : (H₁ : ℤ) ≤ (ct.L ℓ : ℤ) ^ 100 := by
    have : (H₁ : ℝ) ≤ Lr ^ 100 := hpow100 _ (by nlinarith)
    rw [hLr] at this; exact_mod_cast this
  have hH₂100 : (H₂ : ℤ) ≤ (ct.L ℓ : ℤ) ^ 100 := by
    have : (H₂ : ℝ) ≤ Lr ^ 100 := hpow100 _ (by nlinarith)
    rw [hLr] at this; exact_mod_cast this
  have hLc1 : (1 : ℤ) ≤ (ct.L ℓ : ℤ) ^ 100 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ ct.L ℓ))
  -- the three kinds of tests
  have tsingle1 : ∀ h₁ : ℤ, h₁ ≠ 0 → |h₁| ≤ (H₁ : ℤ) → (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      dist1 (h₁ * ((claim_block_deletion_a ct s x M u t t' p.1 : ℝ) / (ct.b : ℝ) ^ p.2)) := by
    intro h₁ h0 hh
    have h9 := (hp 1 h₁ (by norm_num) (by simpa using hLc1) (Int.one_le_abs h0) (hh.trans hH₁100)
      p.2 hvE p.1).1
    rw [← mul_div_assoc]; exact h9
  have tsingle2 : ∀ h₂ : ℤ, h₂ ≠ 0 → |h₂| ≤ (H₂ : ℤ) → (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      dist1 (h₂ * ((claim_block_deletion_a ct s x M u t t' (fun _ => false) : ℝ) / (ct.b : ℝ) ^ ct.B)) := by
    intro h₂ h0 hh
    have h9 := (hp 1 h₂ (by norm_num) (by simpa using hLc1) (Int.one_le_abs h0) (hh.trans hH₂100)
      ct.B hBE (fun _ => false)).1
    rw [← mul_div_assoc]; exact h9
  have tmixed : ∀ h₁ h₂ : ℤ, h₁ ≠ 0 → h₂ ≠ 0 → |h₁| ≤ (H₁ : ℤ) → |h₂| ≤ (H₂ : ℤ) →
      ¬ (p.1 = (fun _ => false) ∧ (h₂ : ℝ) / (ct.b : ℝ) ^ ct.B + (h₁ : ℝ) / (ct.b : ℝ) ^ p.2 = 0) →
      (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        dist1 (h₁ * ((claim_block_deletion_a ct s x M u t t' p.1 : ℝ) / (ct.b : ℝ) ^ p.2)
          + h₂ * ((claim_block_deletion_a ct s x M u t t' (fun _ => false) : ℝ) / (ct.b : ℝ) ^ ct.B)) := by
    intro h₁ h₂ h01 h02 hh1 hh2 hex
    have h9 := (hp h₂ h₁ (Int.one_le_abs h02) (hh2.trans hH₂100) (Int.one_le_abs h01) (hh1.trans hH₁100)
      p.2 hvE p.1).2.2
    rcases h9 with h | h
    · exact absurd h hex
    · have e : (h₁ : ℝ) * ((claim_block_deletion_a ct s x M u t t' p.1 : ℝ) / (ct.b : ℝ) ^ p.2)
          + h₂ * ((claim_block_deletion_a ct s x M u t t' (fun _ => false) : ℝ) / (ct.b : ℝ) ^ ct.B)
          = h₂ * ((claim_block_deletion_a ct s x M u t t' (fun _ => false) : ℤ) : ℝ) / (ct.b : ℝ) ^ ct.B
            + h₁ * ((claim_block_deletion_a ct s x M u t t' p.1 : ℤ) : ℝ) / (ct.b : ℝ) ^ p.2 := by ring
      rw [e]; exact h
  have hbB : (0 : ℝ) < (ct.b : ℝ) ^ ct.B := by positivity
  have hbv : (0 : ℝ) < (ct.b : ℝ) ^ p.2 := by positivity
  by_cases hω : p.1 = (fun _ => false)
  · -- same corner: the exceptional line
    have hvB : p.2 ≠ ct.B := fun h => hnot ⟨hω, h⟩
    refine ⟨((Finset.Icc (-(H₁ : ℤ)) H₁ ×ˢ Finset.Icc (-(H₂ : ℤ)) H₂).filter
      (fun h => h.1 * (ct.b : ℤ) ^ ct.B + h.2 * (ct.b : ℤ) ^ p.2 = 0)), ?_, ?_⟩
    · -- spacing `|v - B| ≥ ℓ''`
      have hsp : ct.B + ct.lexp ℓ ≤ p.2 ∨ p.2 + ct.lexp ℓ ≤ ct.B := by
        unfold Ctx.endpts at hvE
        rcases Finset.mem_insert.1 hvE with h | h
        · left; omega
        · obtain ⟨_, hvv, hdv⟩ := Finset.mem_filter.1 h
          rcases lt_or_gt_of_ne hvB with hlt | hgt
          · right
            have : ct.lexp ℓ ∣ (ct.B - ct.v0 ℓ) - (p.2 - ct.v0 ℓ) := Nat.dvd_sub hdvdB hdv
            rw [show (ct.B - ct.v0 ℓ) - (p.2 - ct.v0 ℓ) = ct.B - p.2 by omega] at this
            have := Nat.le_of_dvd (by omega) this; omega
          · left
            have : ct.lexp ℓ ∣ (p.2 - ct.v0 ℓ) - (ct.B - ct.v0 ℓ) := Nat.dvd_sub hdv hdvdB
            rw [show (p.2 - ct.v0 ℓ) - (ct.B - ct.v0 ℓ) = p.2 - ct.B by omega] at this
            have := Nat.le_of_dvd (by omega) this; omega
      have hbz : (2 : ℤ) ≤ (ct.b : ℤ) := by exact_mod_cast hb
      have hLz : ((ct.L ℓ : ℕ) : ℤ) = (ct.b : ℤ) ^ ct.lexp ℓ := by unfold Ctx.L; push_cast; ring
      rcases hsp with hgt | hlt
      · -- `v > B`: the line is parametrized by `h₂`
        set m := p.2 - ct.B with hm
        have hpm : (ct.b : ℤ) ^ p.2 = (ct.b : ℤ) ^ ct.B * (ct.b : ℤ) ^ m := by
          rw [← pow_add]; congr 1; omega
        have hbm : ((ct.L ℓ : ℕ) : ℤ) ≤ (ct.b : ℤ) ^ m := by
          rw [hLz]; exact pow_le_pow_right₀ (by omega) (by omega)
        set Kq : ℤ := (H₁ : ℤ) / (ct.L ℓ : ℤ) with hKq
        have hcard : ((Finset.Icc (-(H₁ : ℤ)) H₁ ×ˢ Finset.Icc (-(H₂ : ℤ)) H₂).filter
            (fun h => h.1 * (ct.b : ℤ) ^ ct.B + h.2 * (ct.b : ℤ) ^ p.2 = 0)).card ≤
            (Finset.Icc (-Kq) Kq).card := by
          refine Finset.card_le_card_of_injOn (fun h => h.2) ?_ ?_
          · intro h hh
            obtain ⟨hbox, heq⟩ := Finset.mem_filter.1 hh
            obtain ⟨hb1, _⟩ := Finset.mem_product.1 hbox
            rw [Finset.mem_Icc] at hb1
            rw [hpm] at heq
            have hB0 : (ct.b : ℤ) ^ ct.B ≠ 0 := by positivity
            have h1eq : h.1 = -(h.2 * (ct.b : ℤ) ^ m) := by
              have : (ct.b : ℤ) ^ ct.B * (h.1 + h.2 * (ct.b : ℤ) ^ m) = 0 := by linarith
              rcases mul_eq_zero.1 this with h0 | h0
              · exact absurd h0 hB0
              · linarith
            have habs : |h.2| * (ct.L ℓ : ℤ) ≤ H₁ := by
              have : |h.1| ≤ H₁ := abs_le.2 ⟨hb1.1, hb1.2⟩
              rw [h1eq, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (ct.b : ℤ) ^ m)] at this
              exact le_trans (mul_le_mul_of_nonneg_left hbm (abs_nonneg _)) this
            have hLpos : (0 : ℤ) < (ct.L ℓ : ℤ) := by exact_mod_cast (by omega : 0 < ct.L ℓ)
            have : |h.2| ≤ Kq := (Int.le_ediv_iff_mul_le hLpos).2 habs
            show h.2 ∈ (Finset.Icc (-Kq) Kq : Set ℤ)
            rw [Finset.coe_Icc, Set.mem_Icc]; exact abs_le.1 this
          · intro h hh h' hh' heq2
            simp only at heq2
            obtain ⟨_, he⟩ := Finset.mem_filter.1 hh
            obtain ⟨_, he'⟩ := Finset.mem_filter.1 hh'
            rw [heq2] at he
            have hB0 : (ct.b : ℤ) ^ ct.B ≠ 0 := by positivity
            have : h.1 = h'.1 := by
              have := he.trans he'.symm
              have h2 : (h.1 - h'.1) * (ct.b : ℤ) ^ ct.B = 0 := by linarith
              rcases mul_eq_zero.1 h2 with h0 | h0
              · linarith
              · exact absurd h0 hB0
            exact Prod.ext this heq2
        have hKqr : (Kq : ℝ) ≤ 5 / 3 * Lr ^ ρ := by
          have hLpos : (0 : ℤ) < (ct.L ℓ : ℤ) := by exact_mod_cast (by omega : 0 < ct.L ℓ)
          have h1 : Kq * (ct.L ℓ : ℤ) ≤ H₁ := Int.ediv_mul_le _ hLpos.ne'
          have h2 : (Kq : ℝ) * Lr ≤ H₁ := by rw [hLr]; exact_mod_cast h1
          have h3 : (Kq : ℝ) * Lr ≤ 5 / 3 * Lr ^ ρ * Lr := h2.trans hH₁L
          exact le_of_mul_le_mul_right h3 hL0
        have hKq0 : 0 ≤ Kq := Int.ediv_nonneg (by positivity) (by positivity)
        have hIcc : ((Finset.Icc (-Kq) Kq).card : ℝ) = 2 * Kq + 1 := by
          rw [Int.card_Icc]
          have e : ((Kq + 1 - -Kq).toNat : ℤ) = 2 * Kq + 1 := by
            rw [Int.toNat_of_nonneg (by omega)]; ring
          have e' : (((Kq + 1 - -Kq).toNat : ℕ) : ℝ) = (((2 * Kq + 1 : ℤ)) : ℝ) := by
            exact_mod_cast e
          rw [e']; push_cast; ring
        have : ((((Finset.Icc (-(H₁ : ℤ)) H₁ ×ˢ Finset.Icc (-(H₂ : ℤ)) H₂).filter
            (fun h => h.1 * (ct.b : ℤ) ^ ct.B + h.2 * (ct.b : ℤ) ^ p.2 = 0)).card : ℕ) : ℝ)
            ≤ 2 * Kq + 1 := by rw [← hIcc]; exact_mod_cast hcard
        linarith
      · -- `v < B`: only the origin
        set m := ct.B - p.2 with hm
        have hpm : (ct.b : ℤ) ^ ct.B = (ct.b : ℤ) ^ p.2 * (ct.b : ℤ) ^ m := by
          rw [← pow_add]; congr 1; omega
        have hbm : ((ct.L ℓ : ℕ) : ℤ) ≤ (ct.b : ℤ) ^ m := by
          rw [hLz]; exact pow_le_pow_right₀ (by omega) (by omega)
        have hsub : (Finset.Icc (-(H₁ : ℤ)) H₁ ×ˢ Finset.Icc (-(H₂ : ℤ)) H₂).filter
            (fun h => h.1 * (ct.b : ℤ) ^ ct.B + h.2 * (ct.b : ℤ) ^ p.2 = 0) ⊆ {((0 : ℤ), (0 : ℤ))} := by
          intro h hh
          obtain ⟨hbox, heq⟩ := Finset.mem_filter.1 hh
          obtain ⟨_, hb2⟩ := Finset.mem_product.1 hbox
          rw [Finset.mem_Icc] at hb2
          rw [hpm] at heq
          have hv0' : (ct.b : ℤ) ^ p.2 ≠ 0 := by positivity
          have h2eq : h.2 = -(h.1 * (ct.b : ℤ) ^ m) := by
            have : (ct.b : ℤ) ^ p.2 * (h.2 + h.1 * (ct.b : ℤ) ^ m) = 0 := by linarith
            rcases mul_eq_zero.1 this with h0 | h0
            · exact absurd h0 hv0'
            · linarith
          have hH₂L : (H₂ : ℤ) < (ct.L ℓ : ℤ) := by
            have : (H₂ : ℝ) < Lr := by linarith
            rw [hLr] at this; exact_mod_cast this
          have h10 : h.1 = 0 := by
            by_contra h1ne
            have : |h.2| ≤ H₂ := abs_le.2 ⟨hb2.1, hb2.2⟩
            rw [h2eq, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (ct.b : ℤ) ^ m)] at this
            have h1 : 1 ≤ |h.1| := Int.one_le_abs h1ne
            have : (ct.b : ℤ) ^ m ≤ |h.1| * (ct.b : ℤ) ^ m :=
              le_mul_of_one_le_left (by positivity) h1
            omega
          rw [h10, zero_mul, neg_zero] at h2eq
          rw [Finset.mem_singleton]; exact Prod.ext h10 h2eq
        have := Finset.card_le_card hsub
        rw [Finset.card_singleton] at this
        have : ((((Finset.Icc (-(H₁ : ℤ)) H₁ ×ˢ Finset.Icc (-(H₂ : ℤ)) H₂).filter
            (fun h => h.1 * (ct.b : ℤ) ^ ct.B + h.2 * (ct.b : ℤ) ^ p.2 = 0)).card : ℕ) : ℝ) ≤ 1 := by
          exact_mod_cast this
        linarith
    · intro h₁ h₂ hh1 hh2 hne hnot'
      by_cases h01 : h₁ = 0
      · have h02 : h₂ ≠ 0 := fun h => hne (by rw [h01, h])
        rw [h01]; simpa using tsingle2 h₂ h02 hh2
      by_cases h02 : h₂ = 0
      · rw [h02]; simpa using tsingle1 h₁ h01 hh1
      refine tmixed h₁ h₂ h01 h02 hh1 hh2 ?_
      rintro ⟨_, hz⟩
      apply hnot'
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 (abs_le.1 hh1),
        Finset.mem_Icc.2 (abs_le.1 hh2)⟩, ?_⟩
      have : ((h₁ * (ct.b : ℤ) ^ ct.B + h₂ * (ct.b : ℤ) ^ p.2 : ℤ) : ℝ) = 0 := by
        push_cast
        have := congrArg (fun z => z * ((ct.b : ℝ) ^ ct.B * (ct.b : ℝ) ^ p.2)) hz
        simp only [zero_mul] at this
        rw [← this]; field_simp; ring
      exact_mod_cast this
  · -- different corner: no exceptional frequencies
    refine ⟨∅, by simp; linarith, ?_⟩
    intro h₁ h₂ hh1 hh2 hne _
    by_cases h01 : h₁ = 0
    · have h02 : h₂ ≠ 0 := fun h => hne (by rw [h01, h])
      rw [h01]; simpa using tsingle2 h₂ h02 hh2
    by_cases h02 : h₂ = 0
    · rw [h02]; simpa using tsingle1 h₁ h01 hh1
    exact tmixed h₁ h₂ h01 h02 hh1 hh2 (fun h => hω h.1)

/-- (PROVED) endpoint structure for large `ν`: `ℓ'' ≥ 1`, `v0 ≤ B`, `ℓ'' ∣ B - v0`, `B + ℓ'' ≤ A`. -/
theorem claim_block_deletion_restricted_struct (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 / 100 → ∃ ν0 : ℕ,
      ∀ ν, ν0 ≤ ν → 1 ≤ (cts ν).lexp ℓ ∧ (cts ν).v0 ℓ ≤ (cts ν).B ∧
        (cts ν).lexp ℓ ∣ (cts ν).B - (cts ν).v0 ℓ ∧ (cts ν).B + (cts ν).lexp ℓ ≤ (cts ν).A)) := by
  refine regime_mono b P (regime_and (claim_block_deletion_LY b hb P hd)
    (claim_block_deletion_scales b hb P hd)) ?_
  rintro pr ⟨hLY, hSc⟩ ν1 bands hbands ℓ hℓ hℓs
  obtain ⟨θ, hθ, νL, HL⟩ := hLY ν1 bands hbands ℓ hℓ (by linarith)
  obtain ⟨νS, HS⟩ := hSc ν1 bands hbands ℓ hℓ
  refine ⟨max (max νL νS) 200, fun ν hν => ?_⟩
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνS : νS ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν200 : 200 ≤ ν := le_trans (le_max_right _ _) hν
  obtain ⟨-, -, -, hl1⟩ := HL ν hνL
  obtain ⟨hc, hlν, hB5, hBA⟩ := HS ν hνS
  have hνr : (200 : ℝ) ≤ ν := by exact_mod_cast hν200
  have hcB : ⌈(0.01 : ℝ) * Real.logb (⟨b, P, pr, ν, bands ν⟩ : Ctx).b (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y⌉₊ + (⟨b, P, pr, ν, bands ν⟩ : Ctx).lexp ℓ < (⟨b, P, pr, ν, bands ν⟩ : Ctx).B := by
    have h1 : ((⌈(0.01 : ℝ) * Real.logb (⟨b, P, pr, ν, bands ν⟩ : Ctx).b (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y⌉₊ + (⟨b, P, pr, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ) < (⟨b, P, pr, ν, bands ν⟩ : Ctx).B := by
      push_cast
      have : ℓ * ν ≤ ν / 100 := by nlinarith
      linarith
    exact_mod_cast h1
  obtain ⟨-, -, -, hv0B, hdvd⟩ := claim_block_deletion_prev_B (⟨b, P, pr, ν, bands ν⟩ : Ctx) ℓ hl1 hcB hBA
  refine ⟨hl1, hv0B, hdvd, ?_⟩
  -- `B ≤ ν/2`, `A > .9ν - 1`
  have hBh : ((⟨b, P, pr, ν, bands ν⟩ : Ctx).B : ℝ) ≤ 0.5 * ν := by
    show ((Bex P.natDegree ν : ℕ) : ℝ) ≤ 0.5 * ν
    unfold Bex; split_ifs
    · exact (Nat.floor_le (by positivity)).trans (by nlinarith)
    · exact Nat.floor_le (by positivity)
  have hAl : 0.9 * (ν : ℝ) - 1 < (⟨b, P, pr, ν, bands ν⟩ : Ctx).A := by
    show 0.9 * (ν : ℝ) - 1 < ((Aex ν : ℕ) : ℝ)
    unfold Aex; exact Nat.sub_one_lt_floor _
  have : (((⟨b, P, pr, ν, bands ν⟩ : Ctx).B + (⟨b, P, pr, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ) ≤ (⟨b, P, pr, ν, bands ν⟩ : Ctx).A := by
    push_cast
    have : ℓ * ν ≤ ν / 100 := by nlinarith
    linarith
  exact_mod_cast this

/-- (PROVED) `L ≥ 3` and `Y ≥ 1` for large `ν` (`L, Y ≥ X^θ`). -/
theorem claim_block_deletion_restricted_basic (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∃ ν0 : ℕ,
      ∀ ν, ν0 ≤ ν → 3 ≤ (cts ν).L ℓ ∧ 1 ≤ (cts ν).Y)) := by
  refine regime_mono b P (claim_block_deletion_LY b hb P hd) ?_
  rintro pr hLY ν1 bands hbands ℓ hℓ hℓ1
  obtain ⟨θ, hθ, νL, HL⟩ := hLY ν1 bands hbands ℓ hℓ hℓ1
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ θ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hθ).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨ν4, H4⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop 3)
  refine ⟨max νL ν4, fun ν hν => ?_⟩
  obtain ⟨hLX, hYX, -, -⟩ := HL ν (le_trans (le_max_left _ _) hν)
  have h3 := H4 ν (le_trans (le_max_right _ _) hν)
  have hL : (3 : ℝ) ≤ ((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ : ℝ) := le_trans h3 hLX
  have hY : (1 : ℝ) ≤ ((⟨b, P, pr, ν, bands ν⟩ : Ctx).Y : ℝ) := by linarith [le_trans h3 hYX]
  exact ⟨by exact_mod_cast hL, by exact_mod_cast hY⟩

/-- (PROVED) the error inequality `8 Y^{1/4} ≤ L^ρ εJ/L` at one scale, given `Y ≥ 2^64` and
`L ≤ Y^{1/100}`. -/
theorem claim_block_deletion_err_ct (ct : Ctx) (ρ ℓ : ℝ) (hY : (2 : ℝ) ^ 64 ≤ (ct.Y : ℝ))
    (hL1 : (1 : ℝ) ≤ (ct.L ℓ : ℝ)) (hLY : (ct.L ℓ : ℝ) ≤ (ct.Y : ℝ) ^ (1 / 100 : ℝ)) :
    8 / ((ct.Y : ℝ) ^ (-(1 / 4 : ℝ))) ≤
      (ct.L ℓ : ℝ) ^ ρ * ((ct.L ℓ : ℝ) ^ (-1 - ρ) / 10 * ct.J) / (ct.L ℓ : ℝ) := by
  have hY0 : (0 : ℝ) < ct.Y := lt_of_lt_of_le (by positivity) hY
  have hL0 : (0 : ℝ) < (ct.L ℓ : ℝ) := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (ct.Y : ℝ) ^ (1 / 16 : ℝ) := ⟨_, rfl⟩
  have hr16 : (16 : ℝ) ≤ r := by
    have : (16 : ℝ) = ((2 : ℝ) ^ (64 : ℝ)) ^ (1 / 16 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [this, hr]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hY) (by norm_num)
  have hr0 : 0 < r := by linarith
  have hYr : (ct.Y : ℝ) = r ^ 16 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hδ : (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) = (r ^ 4)⁻¹ := by
    rw [hYr, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    have e : ((16 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -((4 : ℕ) : ℝ) := by norm_num
    rw [e, Real.rpow_neg hr0.le, Real.rpow_natCast]
  have hJ : r ^ 8 / 2 ≤ (ct.J : ℝ) := by
    have hs : Real.sqrt (ct.Y : ℝ) = r ^ 8 := by
      rw [hYr, show r ^ 16 = (r ^ 8) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have h1 : r ^ 8 < (ct.J : ℝ) + 1 := by
      have := Real.real_sqrt_lt_nat_sqrt_succ (a := ct.Y)
      rw [hs] at this
      exact_mod_cast this
    have : (2 : ℝ) ≤ r ^ 8 := le_trans (by norm_num) (le_trans hr16 (le_self_pow₀ (by linarith) (by norm_num)))
    linarith
  have hLr : (ct.L ℓ : ℝ) ≤ r := by
    refine hLY.trans ?_
    rw [hr]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hcomb : (ct.L ℓ : ℝ) ^ ρ * ((ct.L ℓ : ℝ) ^ (-1 - ρ) / 10 * ct.J) / (ct.L ℓ : ℝ)
      = (ct.J : ℝ) / (10 * (ct.L ℓ : ℝ) ^ 2) := by
    have e : (ct.L ℓ : ℝ) ^ ρ * (ct.L ℓ : ℝ) ^ (-1 - ρ) = ((ct.L ℓ : ℝ))⁻¹ := by
      rw [← Real.rpow_add hL0, show ρ + (-1 - ρ) = -1 by ring, Real.rpow_neg_one]
    calc (ct.L ℓ : ℝ) ^ ρ * ((ct.L ℓ : ℝ) ^ (-1 - ρ) / 10 * ct.J) / (ct.L ℓ : ℝ)
        = ((ct.L ℓ : ℝ) ^ ρ * (ct.L ℓ : ℝ) ^ (-1 - ρ)) * ct.J / (10 * (ct.L ℓ : ℝ)) := by ring
      _ = _ := by
          rw [e]; field_simp
          try ring
  rw [hδ, hcomb, div_inv_eq_mul, le_div_iff₀ (by positivity)]
  have hL2 : (ct.L ℓ : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hL0.le hLr 2
  have h1 : 8 * r ^ 4 * (10 * (ct.L ℓ : ℝ) ^ 2) ≤ 80 * r ^ 6 := by
    have := mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ 80 * r ^ 4)
    calc 8 * r ^ 4 * (10 * (ct.L ℓ : ℝ) ^ 2) = 80 * r ^ 4 * (ct.L ℓ : ℝ) ^ 2 := by ring
      _ ≤ 80 * r ^ 4 * r ^ 2 := this
      _ = 80 * r ^ 6 := by ring
  have h2 : 80 * r ^ 6 ≤ r ^ 8 / 2 := by
    have : (160 : ℝ) ≤ r ^ 2 := by nlinarith
    nlinarith [pow_pos hr0 6]
  linarith

/-- (PROVED) the error inequality for large `ν` and `ℓ ≤ 1/100`. -/
theorem claim_block_deletion_restricted_err (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 / 100 → ∃ ν0 : ℕ,
      ∀ ν, ν0 ≤ ν → ∀ ρ : ℝ, 8 / ((cts ν).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((cts ν).L ℓ : ℝ) ^ ρ * (((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν).J) / ((cts ν).L ℓ : ℝ))) := by
  refine regime_mono b P (claim_block_deletion_LY b hb P hd) ?_
  rintro pr hLY ν1 bands hbands ℓ hℓ hℓs
  obtain ⟨θ, hθ, νL, HL⟩ := hLY ν1 bands hbands ℓ hℓ (by linarith)
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ θ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hθ).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨ν4, H4⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop ((2 : ℝ) ^ 64))
  refine ⟨max νL ν4, fun ν hν ρ => ?_⟩
  obtain ⟨hLX, hYX, -, -⟩ := HL ν (le_trans (le_max_left _ _) hν)
  have hY : (2 : ℝ) ^ 64 ≤ ((⟨b, P, pr, ν, bands ν⟩ : Ctx).Y : ℝ) := le_trans (H4 ν (le_trans (le_max_right _ _) hν)) hYX
  have hY1 : (1 : ℝ) ≤ (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y := le_trans (by norm_num) hY
  have hY0 : (0 : ℝ) < (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y := by linarith
  have hL1 : (1 : ℝ) ≤ ((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (show 0 < b by omega)
  have hb1' : (1 : ℝ) < ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) := hb1
  have hLYl : ((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ : ℝ) ≤ ((⟨b, P, pr, ν, bands ν⟩ : Ctx).Y : ℝ) ^ (1 / 100 : ℝ) := by
    have hlog : 0 ≤ Real.logb (⟨b, P, pr, ν, bands ν⟩ : Ctx).b (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y := Real.logb_nonneg hb1' hY1
    have h1 : ((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ : ℝ) ≤ ((⟨b, P, pr, ν, bands ν⟩ : Ctx).Y : ℝ) ^ ℓ := by
      unfold Ctx.L Ctx.lexp; push_cast
      rw [← Real.rpow_natCast]
      calc ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ ((⌊ℓ * Real.logb ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y⌋₊ : ℕ) : ℝ)
          ≤ ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ (ℓ * Real.logb (⟨b, P, pr, ν, bands ν⟩ : Ctx).b (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y) :=
            Real.rpow_le_rpow_of_exponent_le hb1'.le (Nat.floor_le (by positivity))
        _ = ((⟨b, P, pr, ν, bands ν⟩ : Ctx).Y : ℝ) ^ ℓ := by
            rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1'.ne' hY0]
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hY1 hℓs)
  exact claim_block_deletion_err_ct (⟨b, P, pr, ν, bands ν⟩ : Ctx) ρ ℓ hY hL1 hLYl

/-- (PROVED) lower half of Erdős–Turán for a progression. -/
theorem claim_block_deletion_ET_lower (T : ℕ) (ξ β0 α ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (H : ℕ)
    (δ : ℝ) (hδ : 0 < δ) (htest : ∀ h : ℕ, 1 ≤ h → h ≤ H → δ ≤ dist1 ((h : ℝ) * ξ)) :
    T * ℓ - 8 * T / ((H : ℝ) + 1) - (1 + Real.log H) / δ ≤
      (DigitSums.ErdosTuran.rcount (fun t : Fin T => (t : ℝ) * ξ + β0) α ℓ : ℝ) := by
  have hET := DigitSums.ErdosTuran.erdos_turan_AP T ξ β0 α ℓ hℓ0 hℓ1 H (fun h hh => by
    have := htest h (Finset.mem_Icc.1 hh).1 (Finset.mem_Icc.1 hh).2
    intro h0; unfold dist1 at this; rw [h0, abs_zero] at this; linarith)
  have hsum : ∑ h ∈ Finset.Icc 1 H, 1 / ((h : ℝ) * |(h : ℝ) * ξ - round ((h : ℝ) * ξ)|)
      ≤ (1 + Real.log H) / δ := by
    calc _ ≤ ∑ h ∈ Finset.Icc 1 H, (1 / δ) * (1 / (h : ℝ)) := by
          refine Finset.sum_le_sum fun h hh => ?_
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hh
          have hp : (0 : ℝ) < h := by exact_mod_cast h1
          have := htest h h1 h2
          unfold dist1 at this
          have hpos : 0 < |(h : ℝ) * ξ - round ((h : ℝ) * ξ)| := lt_of_lt_of_le hδ this
          rw [one_div_mul_one_div, one_div_le_one_div (mul_pos hp hpos) (mul_pos hδ hp)]
          nlinarith
      _ = (1 / δ) * ∑ i ∈ Finset.range H, (1 : ℝ) / ((i : ℝ) + 1) := by
          rw [← Finset.mul_sum]
          congr 1
          have hI : Finset.Icc 1 H = (Finset.range H).image (· + 1) := by
            ext i; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨i - 1, by omega, by omega⟩
            · rintro ⟨a, ha, rfl⟩; omega
          rw [hI, Finset.sum_image (fun a _ b _ h => by simpa using h)]
          refine Finset.sum_congr rfl fun i _ => ?_
          push_cast; ring
      _ ≤ (1 / δ) * (1 + Real.log H) := mul_le_mul_of_nonneg_left (harm_real H) (by positivity)
      _ = _ := by ring
  have := (abs_le.1 hET).1
  linarith

/-- (PROVED) the restricted draw set at one scale has `≥ εJ` elements. -/
theorem claim_block_deletion_card_ct (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (ℓ ρ : ℝ) (D : ℕ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 10)
    (hY : (2 : ℝ) ^ 160 ≤ (ct.Y : ℝ)) (hL3 : (3 : ℝ) ≤ (ct.L ℓ : ℝ))
    (hLY : (ct.L ℓ : ℝ) ≤ (ct.Y : ℝ) ^ (1 / 100 : ℝ))
    (i : Fin (claim_block_deletion_K ct (N := N) ℓ D)) (p : (Fin N → Bool) × ℕ)
    (hcase : (claim_block_deletion_steps ct (N := N) ℓ D).get i = some p) (hv0 : p.2 ≠ ct.v0 ℓ)
    (htest : ∀ h : ℕ, 1 ≤ h → h ≤ ct.L ℓ ^ 100 → (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      dist1 ((h : ℝ) * ((claim_block_deletion_a ct s x M u t t' p.1 : ℝ) / (ct.b : ℝ) ^ p.2))) :
    (ct.L ℓ : ℝ) ^ (-1 - ρ) / 10 * ct.J ≤ (claim_block_deletion_T ct s x M u t t' ℓ ρ D i).card := by
  set ξ : ℝ := (claim_block_deletion_a ct s x M u t t' p.1 : ℝ) / (ct.b : ℝ) ^ p.2 with hξ
  set Lr : ℝ := (ct.L ℓ : ℝ) with hLr
  have hL0 : (0 : ℝ) < Lr := by linarith
  set ε : ℝ := Lr ^ (-1 - ρ) / 10 with hε
  have hε0 : 0 < ε := by positivity
  have hεlow : 1 / (10 * Lr ^ 2) ≤ ε := by
    have : Lr ^ (-2 : ℝ) ≤ Lr ^ (-1 - ρ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg hL0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    rw [hε, one_div, mul_inv, mul_comm]; push_cast at this ⊢; linarith
  have hεle : ε ≤ 1 / 30 := by
    have : Lr ^ (-1 - ρ) ≤ Lr ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg_one] at this
    have : Lr⁻¹ ≤ 1 / 3 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hL3
    rw [hε]; linarith
  -- the draw set contains the progression points in an arc
  have hTi : claim_block_deletion_T ct s x M u t t' ℓ ρ D i =
      ((Finset.range ct.J).filter (fun τ : ℕ =>
        dist1 ((claim_block_deletion_a ct s x M u t t' p.1 : ℝ) * τ / (ct.b : ℝ) ^ p.2)
          ≤ (ct.L ℓ : ℝ) ^ (-1 - ρ) / 10)).image (fun τ : ℕ => (τ : ℤ)) := by
    unfold claim_block_deletion_T; rw [hcase]
    simp only [claim_block_deletion_Tstep, if_neg hv0]
  have hinj : Function.Injective (fun τ : ℕ => (τ : ℤ)) := Nat.cast_injective
  have hδ0 : (0 : ℝ) < (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have : (0 : ℝ) < ct.Y := lt_of_lt_of_le (by positivity) hY
    positivity
  have hlow := claim_block_deletion_ET_lower ct.J ξ 0 (-ε) (2 * ε) (by positivity) (by linarith)
    (ct.L ℓ ^ 100) _ hδ0 htest
  have hrc : (DigitSums.ErdosTuran.rcount (fun t : Fin ct.J => (t : ℝ) * ξ + 0) (-ε) (2 * ε) : ℝ) ≤
      (claim_block_deletion_T ct s x M u t t' ℓ ρ D i).card := by
    rw [hTi, Finset.card_image_of_injective _ hinj]
    unfold DigitSums.ErdosTuran.rcount
    have : (Finset.univ.filter fun n : Fin ct.J => Int.fract ((n : ℝ) * ξ + 0 - -ε) < 2 * ε).card ≤
        ((Finset.range ct.J).filter (fun τ : ℕ =>
          dist1 ((claim_block_deletion_a ct s x M u t t' p.1 : ℝ) * τ / (ct.b : ℝ) ^ p.2)
            ≤ (ct.L ℓ : ℝ) ^ (-1 - ρ) / 10)).card := by
      refine Finset.card_le_card_of_injOn (fun n => (n : ℕ)) ?_ (fun a _ b _ h => Fin.ext h)
      intro n hn
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hn
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      refine ⟨n.2, ?_⟩
      set z : ℝ := (n : ℝ) * ξ
      have hz : (claim_block_deletion_a ct s x M u t t' p.1 : ℝ) * ((n : ℕ) : ℝ) / (ct.b : ℝ) ^ p.2 = z := by
        simp only [z, hξ]; ring
      rw [hz]
      have hf := Int.fract_nonneg (z + 0 - -ε)
      have e : z = (Int.fract (z + 0 - -ε) - ε) + (⌊z + 0 - -ε⌋ : ℝ) := by
        rw [Int.fract]; ring
      unfold dist1
      calc |z - round z| ≤ |z - (⌊z + 0 - -ε⌋ : ℤ)| := round_le _ _
        _ ≤ ε := by
            rw [abs_le]; constructor <;> linarith
    exact_mod_cast this
  -- error terms
  have hY0 : (0 : ℝ) < ct.Y := lt_of_lt_of_le (by positivity) hY
  have hY1 : (1 : ℝ) ≤ ct.Y := le_trans (by norm_num) hY
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (ct.Y : ℝ) ^ (1 / 16 : ℝ) := ⟨_, rfl⟩
  have hr1024 : (1024 : ℝ) ≤ r := by
    have : (1024 : ℝ) = ((2 : ℝ) ^ (160 : ℝ)) ^ (1 / 16 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [this, hr]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hY) (by norm_num)
  have hr0 : 0 < r := by linarith
  have hYr : (ct.Y : ℝ) = r ^ 16 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hδ : (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) = (r ^ 4)⁻¹ := by
    rw [hYr, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    have e : ((16 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -((4 : ℕ) : ℝ) := by norm_num
    rw [e, Real.rpow_neg hr0.le, Real.rpow_natCast]
  have hJ : r ^ 8 / 2 ≤ (ct.J : ℝ) := by
    have hs : Real.sqrt (ct.Y : ℝ) = r ^ 8 := by
      rw [hYr, show r ^ 16 = (r ^ 8) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have h1 : r ^ 8 < (ct.J : ℝ) + 1 := by
      have := Real.real_sqrt_lt_nat_sqrt_succ (a := ct.Y)
      rw [hs] at this
      exact_mod_cast this
    have : (2 : ℝ) ≤ r ^ 8 := le_trans (by norm_num) (le_trans hr1024 (le_self_pow₀ (by linarith) (by norm_num)))
    linarith
  have hLrr : Lr ≤ r := hLY.trans (by rw [hr]; exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
  have hlogH : 1 + Real.log ((ct.L ℓ ^ 100 : ℕ) : ℝ) ≤ 17 * r := by
    rw [show ((ct.L ℓ ^ 100 : ℕ) : ℝ) = Lr ^ 100 by rw [hLr]; push_cast; ring, Real.log_pow]
    have h1 : Real.log Lr ≤ (1 / 100) * Real.log ct.Y := by
      have := Real.log_le_log hL0 hLY
      rwa [Real.log_rpow hY0] at this
    have h2 : Real.log ct.Y ≤ 16 * r := by
      have := Real.log_le_rpow_div hY0.le (show (0 : ℝ) < 1 / 16 by norm_num)
      rw [hr]; linarith [show (ct.Y : ℝ) ^ (1 / 16 : ℝ) / (1 / 16) = 16 * (ct.Y : ℝ) ^ (1 / 16 : ℝ) by ring]
    push_cast; linarith
  have hJ0 : (0 : ℝ) ≤ ct.J := by positivity
  have t1 : (1 + Real.log ((ct.L ℓ ^ 100 : ℕ) : ℝ)) / (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ε * ct.J / 2 := by
    rw [hδ, div_inv_eq_mul]
    have hr2 : Lr ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hL0.le hLrr 2
    have hεr : 1 / (10 * r ^ 2) ≤ ε :=
      le_trans (one_div_le_one_div_of_le (by positivity) (by nlinarith)) hεlow
    have h1 : (1 + Real.log ((ct.L ℓ ^ 100 : ℕ) : ℝ)) * r ^ 4 ≤ 17 * r ^ 5 := by
      have := mul_le_mul_of_nonneg_right hlogH (by positivity : (0 : ℝ) ≤ r ^ 4)
      calc _ ≤ 17 * r * r ^ 4 := this
        _ = 17 * r ^ 5 := by ring
    have h2 : 17 * r ^ 5 ≤ 1 / (10 * r ^ 2) * (r ^ 8 / 2) / 2 := by
      rw [show 1 / (10 * r ^ 2) * (r ^ 8 / 2) / 2 = r ^ 6 / 40 by field_simp; ring]
      have : 17 * r ^ 5 * 40 ≤ r ^ 6 := by nlinarith [pow_pos hr0 5]
      linarith
    have h3 : 1 / (10 * r ^ 2) * (r ^ 8 / 2) / 2 ≤ ε * ct.J / 2 := by
      have := mul_le_mul hεr hJ (by positivity) hε0.le
      linarith
    linarith
  have t2 : 8 * (ct.J : ℝ) / (((ct.L ℓ ^ 100 : ℕ) : ℝ) + 1) ≤ ε * ct.J / 2 := by
    have hH : ((ct.L ℓ ^ 100 : ℕ) : ℝ) = Lr ^ 100 := by rw [hLr]; push_cast; ring
    rw [hH]
    have h98 : (160 : ℝ) * Lr ^ 2 ≤ Lr ^ 100 + 1 := by
      have a1 : (3 : ℝ) ^ 5 ≤ Lr ^ 5 := pow_le_pow_left₀ (by norm_num) hL3 5
      have a2 : Lr ^ 5 ≤ Lr ^ 98 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have a3 : Lr ^ 100 = Lr ^ 98 * Lr ^ 2 := by rw [← pow_add]
      have a4 : (160 : ℝ) ≤ Lr ^ 98 := by norm_num at a1; linarith
      rw [a3]
      have := mul_le_mul_of_nonneg_right a4 (by positivity : (0 : ℝ) ≤ Lr ^ 2)
      linarith
    calc 8 * (ct.J : ℝ) / (Lr ^ 100 + 1) ≤ 8 * ct.J / (160 * Lr ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h98
      _ = 1 / (10 * Lr ^ 2) * ct.J / 2 := by field_simp; ring
      _ ≤ ε * ct.J / 2 := by
          have := mul_le_mul_of_nonneg_right hεlow hJ0
          linarith
  have : (ct.J : ℝ) * (2 * ε) - 8 * ct.J / (((ct.L ℓ ^ 100 : ℕ) : ℝ) + 1)
      - (1 + Real.log ((ct.L ℓ ^ 100 : ℕ) : ℝ)) / (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≥ ε * ct.J := by
    linarith
  have := hlow.trans hrc
  rw [hε] at *
  linarith

/-- (d2-card) PROVED (via `claim_block_deletion_card_ct`): for a restricted step the draw set has `≥ εJ` elements (`ε = L^{-1-ρ}/10`;
lower half of `erdos_turan_AP` for `a_ω τ/b^v`, `τ < J`, with the first test of (9) at `v`; errors
absorbed by `J ≥ √Y/2`, `L ≤ Y^ℓ`). -/
theorem claim_block_deletion_restricted_card (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
    ∀ i : Fin (claim_block_deletion_K (cts ν) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (claim_block_deletion_steps (cts ν) (N := N) ℓ D).get i = some p → p.2 ≠ (cts ν).v0 ℓ →
      ((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν).J ≤ (claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D i).card)) := by
  refine regime_mono b P (claim_block_deletion_LY b hb P hd) ?_
  rintro pr hLY ν1 bands hbands
  refine ⟨1 / 100, by norm_num, fun ℓ hℓ hℓs Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨θ, hθ, νL, HL⟩ := hLY ν1 bands hbands ℓ hℓ (by linarith)
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ θ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hθ).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨ν4, H4⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop ((2 : ℝ) ^ 160))
  refine ⟨max νL ν4, fun ν hν N hN s hs x hx M hM u hu t ht' t' ht'' hp i p hcase hv0 => ?_⟩
  obtain ⟨hLX, hYX, -, -⟩ := HL ν (le_trans (le_max_left _ _) hν)
  have h4 := H4 ν (le_trans (le_max_right _ _) hν)
  have hY : (2 : ℝ) ^ 160 ≤ ((⟨b, P, pr, ν, bands ν⟩ : Ctx).Y : ℝ) := le_trans h4 hYX
  have hL3 : (3 : ℝ) ≤ ((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ : ℝ) := le_trans (le_trans (by norm_num) h4) hLX
  have hY1 : (1 : ℝ) ≤ (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y := le_trans (by norm_num) hY
  have hY0 : (0 : ℝ) < (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y := by linarith
  have hb1' : (1 : ℝ) < ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) := hb1
  have hLYl : ((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ : ℝ) ≤ ((⟨b, P, pr, ν, bands ν⟩ : Ctx).Y : ℝ) ^ (1 / 100 : ℝ) := by
    have hlog : 0 ≤ Real.logb (⟨b, P, pr, ν, bands ν⟩ : Ctx).b (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y := Real.logb_nonneg hb1' hY1
    have h1 : ((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ : ℝ) ≤ ((⟨b, P, pr, ν, bands ν⟩ : Ctx).Y : ℝ) ^ ℓ := by
      unfold Ctx.L Ctx.lexp; push_cast
      rw [← Real.rpow_natCast]
      calc ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ ((⌊ℓ * Real.logb ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y⌋₊ : ℕ) : ℝ)
          ≤ ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ (ℓ * Real.logb (⟨b, P, pr, ν, bands ν⟩ : Ctx).b (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y) :=
            Real.rpow_le_rpow_of_exponent_le hb1'.le (Nat.floor_le (by positivity))
        _ = ((⟨b, P, pr, ν, bands ν⟩ : Ctx).Y : ℝ) ^ ℓ := by
            rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1'.ne' hY0]
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hY1 hℓs.le)
  -- `v` is an endpoint
  have hmem : some p ∈ claim_block_deletion_steps (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D := List.mem_iff_get.2 ⟨i, hcase⟩
  have hpdel : p ∈ claim_block_deletion_del (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ := by
    unfold claim_block_deletion_steps at hmem
    rcases List.mem_append.1 hmem with h | h
    · obtain ⟨q, hq, hqp⟩ := List.mem_map.1 h
      rw [Option.some_inj] at hqp; rw [← hqp]; exact Finset.mem_toList.1 hq
    · exact absurd (List.eq_of_mem_replicate h) (by simp)
  have hvE : p.2 ∈ (⟨b, P, pr, ν, bands ν⟩ : Ctx).endpts ℓ := (Finset.mem_product.1 (Finset.mem_filter.1 hpdel).1).2
  have hLc1 : (1 : ℤ) ≤ ((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ : ℤ) ^ 100 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (show 0 < b by omega))
  refine claim_block_deletion_card_ct (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D hρ hρ' hY hL3 hLYl i p hcase hv0 ?_
  intro h h1 h2
  have h9 := (hp 1 (h : ℤ) (by norm_num) (by simpa using hLc1) (by simp; omega)
    (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h2) p.2 hvE p.1).1
  rw [Int.cast_natCast] at h9
  rw [← mul_div_assoc]; exact h9

/-- (d2-lower) PROVED from `claim_block_deletion_restricted_card` and
`claim_block_deletion_restricted_err`. -/
theorem claim_block_deletion_restricted_lower (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
    ∀ i : Fin (claim_block_deletion_K (cts ν) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (claim_block_deletion_steps (cts ν) (N := N) ℓ D).get i = some p → p.2 ≠ (cts ν).v0 ℓ →
      ((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν).J ≤ (claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D i).card ∧
      8 / ((cts ν).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((cts ν).L ℓ : ℝ) ^ ρ * (((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν).J) / ((cts ν).L ℓ : ℝ))) := by
  refine regime_mono b P (regime_and (claim_block_deletion_restricted_card b hb P hd hlead γ hγ D)
    (claim_block_deletion_restricted_err b hb P hd)) ?_
  rintro pr ⟨hS, hE⟩ ν1 bands hbands
  obtain ⟨ℓ0, hℓ0, HS⟩ := hS ν1 bands hbands
  refine ⟨min ℓ0 (1 / 100), lt_min hℓ0 (by norm_num), fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨ν0, HS'⟩ := HS ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax ρ hρ hρ'
  obtain ⟨ν2, HE⟩ := hE ν1 bands hbands ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)).le
  refine ⟨max ν0 ν2, fun ν hν N hN s hs x hx M hM u hu t ht t' ht' hp i p hcase hv0 => ?_⟩
  exact ⟨HS' ν (le_trans (le_max_left _ _) hν) N hN s hs x hx M hM u hu t ht t' ht' hp i p hcase hv0,
    HE ν (le_trans (le_max_right _ _) hν) ρ⟩

/-- (d2-sizes) PROVED from `claim_block_deletion_restricted_lower` and
`claim_block_deletion_restricted_basic`. -/
theorem claim_block_deletion_restricted_sizes (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
    ∀ i : Fin (claim_block_deletion_K (cts ν) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (claim_block_deletion_steps (cts ν) (N := N) ℓ D).get i = some p → p.2 ≠ (cts ν).v0 ℓ →
      3 ≤ (cts ν).L ℓ ∧ 1 ≤ (cts ν).Y ∧
      ((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν).J ≤ (claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D i).card ∧
      8 / ((cts ν).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((cts ν).L ℓ : ℝ) ^ ρ * (((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν).J) / ((cts ν).L ℓ : ℝ))) := by
  refine regime_mono b P (regime_and (claim_block_deletion_restricted_lower b hb P hd hlead γ hγ D)
    (claim_block_deletion_restricted_basic b hb P hd)) ?_
  rintro pr ⟨hS, hB⟩ ν1 bands hbands
  obtain ⟨ℓ0, hℓ0, HS⟩ := hS ν1 bands hbands
  refine ⟨min ℓ0 1, lt_min hℓ0 one_pos, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨ν0, HS'⟩ := HS ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax ρ hρ hρ'
  obtain ⟨ν2, HB⟩ := hB ν1 bands hbands ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)).le
  refine ⟨max ν0 ν2, fun ν hν N hN s hs x hx M hM u hu t ht t' ht' hp i p hcase hv0 => ?_⟩
  obtain ⟨h1, h2⟩ := HS' ν (le_trans (le_max_left _ _) hν) N hN s hs x hx M hM u hu t ht t' ht'
    hp i p hcase hv0
  obtain ⟨h3, h4⟩ := HB ν (le_trans (le_max_right _ _) hν)
  exact ⟨h3, h4, h1, h2⟩

/-- (d2-inputs) PROVED from `claim_block_deletion_restricted_sizes`,
`claim_block_deletion_restricted_struct` and `claim_block_deletion_restricted_tests_ct`. -/
theorem claim_block_deletion_restricted_inputs (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
    ∀ i : Fin (claim_block_deletion_K (cts ν) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (claim_block_deletion_steps (cts ν) (N := N) ℓ D).get i = some p → p.2 ≠ (cts ν).v0 ℓ →
      3 ≤ (cts ν).L ℓ ∧ 1 ≤ (cts ν).Y ∧
      ((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν).J ≤ (claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D i).card ∧
      8 / ((cts ν).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((cts ν).L ℓ : ℝ) ^ ρ * (((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν).J) / ((cts ν).L ℓ : ℝ) ∧
      ∃ Ex : Finset (ℤ × ℤ), (1 + Ex.card : ℝ) ≤ 7 * ((cts ν).L ℓ : ℝ) ^ ρ ∧
        ∀ h₁ h₂ : ℤ, |h₁| ≤ (⌊1 / (6 * (((cts ν).L ℓ : ℝ) ^ (-1 - ρ) / 10))⌋₊ : ℤ) →
          |h₂| ≤ (⌊1 / (3 * (1 / ((cts ν).L ℓ : ℝ)))⌋₊ : ℤ) → (h₁, h₂) ≠ (0, 0) → (h₁, h₂) ∉ Ex →
          ((cts ν).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
            dist1 (h₁ * ((claim_block_deletion_a (cts ν) s x M u t t' p.1 : ℝ) / ((cts ν).b : ℝ) ^ p.2)
              + h₂ * ((claim_block_deletion_a (cts ν) s x M u t t' (fun _ => false) : ℝ)
                / ((cts ν).b : ℝ) ^ (cts ν).B)))) := by
  refine regime_mono b P (regime_and (claim_block_deletion_restricted_sizes b hb P hd hlead γ hγ D)
    (claim_block_deletion_restricted_struct b hb P hd)) ?_
  rintro pr ⟨hS, hT⟩ ν1 bands hbands
  obtain ⟨ℓ0, hℓ0, HS⟩ := hS ν1 bands hbands
  refine ⟨min ℓ0 (1 / 100), lt_min hℓ0 (by norm_num), fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨ν0, HS'⟩ := HS ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax ρ hρ hρ'
  obtain ⟨ν2, HT⟩ := hT ν1 bands hbands ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)).le
  refine ⟨max ν0 ν2, fun ν hν N hN s hs x hx M hM u hu t ht t' ht' hp i p hcase hv0 => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := HS' ν (le_trans (le_max_left _ _) hν) N hN s hs x hx M hM u hu t ht t' ht'
    hp i p hcase hv0
  obtain ⟨h5, h6, h7, h8⟩ := HT ν (le_trans (le_max_right _ _) hν)
  exact ⟨h1, h2, h3, h4, claim_block_deletion_restricted_tests_ct _ hb s x M u t t' ℓ ρ D hρ hρ' h5 h6 h7 h8
    hp i p hcase hv0⟩

open scoped Classical in
/-- (d2-restricted count) PROVED from `claim_block_deletion_fejer2` and
`claim_block_deletion_restricted_inputs`: for a restricted step of block `(ω, v)`, `v ≠ v0`, and every
shift `c`, at most a fraction `2017 L^ρ / L` of the restricted draws `a` have `a_0 a / U mod 1` in the
arc `[c, c + 1/L)`. -/
theorem claim_block_deletion_restricted_count (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
    ∀ i : Fin (claim_block_deletion_K (cts ν) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (claim_block_deletion_steps (cts ν) (N := N) ℓ D).get i = some p → p.2 ≠ (cts ν).v0 ℓ →
      ∀ c : ℝ,
      ((((claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D i).filter (fun a : ℤ =>
          Int.fract ((claim_block_deletion_a (cts ν) s x M u t t' (fun _ => false) : ℝ) * (a : ℝ)
            / ((cts ν).b : ℝ) ^ (cts ν).B - c) < 1 / ((b ^ (cts ν).lexp ℓ : ℕ) : ℝ))).card : ℕ) : ℝ)
        ≤ C * ((cts ν).L ℓ : ℝ) ^ ρ / ((cts ν).L ℓ : ℝ) *
            (claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D i).card)) := by
  refine regime_mono b P (claim_block_deletion_restricted_inputs b hb P hd hlead γ hγ D) ?_
  rintro pr hI ν1 bands hbands
  obtain ⟨ℓ0, hℓ0, HI⟩ := hI ν1 bands hbands
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨ν0, HI'⟩ := HI ℓ hℓ hℓ' Nmax ρ hρ hρ'
  refine ⟨2017, by norm_num, ν0, fun ν hν N hN s hs x hx M hM u hu t ht t' ht' hp i p hcase hv0 c => ?_⟩
  obtain ⟨hL3, hY1, hTlow, hasy, Ex, hEx, htest⟩ := HI' ν hν N hN s hs x hx M hM u hu t ht t' ht' hp i p hcase hv0
  set Lr : ℝ := ((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ : ℝ) with hLr
  have hL3r : (3 : ℝ) ≤ Lr := by rw [hLr]; exact_mod_cast hL3
  have hL0 : (0 : ℝ) < Lr := by linarith
  set ε : ℝ := Lr ^ (-1 - ρ) / 10 with hε
  have hε0 : 0 < ε := by positivity
  have hLm : Lr ^ (-1 - ρ) ≤ 1 / 3 := by
    have h1 : Lr ^ (-1 - ρ) ≤ Lr ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg_one] at h1
    have : Lr⁻¹ ≤ 1 / 3 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hL3r
    linarith
  have hε6 : ε ≤ 1 / 6 := by rw [hε]; linarith
  have hw0 : 0 < 1 / Lr := by positivity
  have hw3 : 1 / Lr ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hL3r
  have hδ : (0 : ℝ) < ((⟨b, P, pr, ν, bands ν⟩ : Ctx).Y : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have : (0 : ℝ) < ((⟨b, P, pr, ν, bands ν⟩ : Ctx).Y : ℝ) := by exact_mod_cast hY1
    positivity
  have hf := claim_block_deletion_fejer2 (⟨b, P, pr, ν, bands ν⟩ : Ctx).J
    ((claim_block_deletion_a (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' p.1 : ℝ) / ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ p.2)
    ((claim_block_deletion_a (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ) / ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).B)
    c ε (1 / Lr) _ hε0 hε6 hw0 hw3 hδ Ex htest
  -- the draw set
  have hTi : claim_block_deletion_T (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i =
      ((Finset.range (⟨b, P, pr, ν, bands ν⟩ : Ctx).J).filter (fun τ : ℕ =>
        dist1 ((claim_block_deletion_a (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' p.1 : ℝ) * τ / ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ p.2)
          ≤ ((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ : ℝ) ^ (-1 - ρ) / 10)).image (fun τ : ℕ => (τ : ℤ)) := by
    unfold claim_block_deletion_T; rw [hcase]
    simp only [claim_block_deletion_Tstep, if_neg hv0]
  have hinj : Function.Injective (fun τ : ℕ => (τ : ℤ)) := Nat.cast_injective
  have hcount : (((claim_block_deletion_T (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i).filter (fun a : ℤ =>
        Int.fract ((claim_block_deletion_a (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ) * (a : ℝ)
          / ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).B - c) < 1 / ((b ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ))).card : ℝ)
      ≤ (((Finset.range (⟨b, P, pr, ν, bands ν⟩ : Ctx).J).filter (fun a : ℕ =>
        dist1 ((a : ℝ) * ((claim_block_deletion_a (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' p.1 : ℝ) / ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ p.2)) ≤ ε ∧
        Int.fract ((a : ℝ) * ((claim_block_deletion_a (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ)
          / ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).B) - c) < 1 / Lr)).card : ℝ) := by
    rw [hTi, Finset.filter_image, Finset.card_image_of_injective _ hinj]
    have : ∀ a ∈ Finset.range (⟨b, P, pr, ν, bands ν⟩ : Ctx).J, True := fun _ _ => trivial
    exact_mod_cast Finset.card_le_card (fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := ha
      refine ⟨h1, (le_of_eq (by congr 1; push_cast; ring)).trans h2,
        lt_of_eq_of_lt (by congr 1; push_cast; ring) h3⟩)
  refine hcount.trans (hf.trans ?_)
  -- arithmetic
  have hH1 : 1 / (6 * ε) ≤ (⌊1 / (6 * ε)⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hH2 : Lr / 3 ≤ (⌊1 / (3 * (1 / Lr))⌋₊ : ℝ) + 1 := by
    have h1 := (Nat.lt_floor_add_one (1 / (3 * (1 / Lr)))).le
    have e : 1 / (3 * (1 / Lr)) = Lr / 3 := by field_simp
    calc Lr / 3 = 1 / (3 * (1 / Lr)) := e.symm
      _ ≤ _ := h1
  have hprod : 1 / (6 * ε) * (Lr / 3) ≤ ((⌊1 / (6 * ε)⌋₊ : ℝ) + 1) * ((⌊1 / (3 * (1 / Lr))⌋₊ : ℝ) + 1) :=
    mul_le_mul hH1 hH2 (by positivity) (by positivity)
  have hJ0 : (0 : ℝ) ≤ (⟨b, P, pr, ν, bands ν⟩ : Ctx).J := by positivity
  have hEx0 : (0 : ℝ) ≤ 1 + Ex.card := by positivity
  have hmain : 16 * ((⟨b, P, pr, ν, bands ν⟩ : Ctx).J : ℝ) * (1 + Ex.card) /
      (((⌊1 / (6 * ε)⌋₊ : ℝ) + 1) * ((⌊1 / (3 * (1 / Lr))⌋₊ : ℝ) + 1))
      ≤ 2016 * Lr ^ ρ * (ε * (⟨b, P, pr, ν, bands ν⟩ : Ctx).J) / Lr := by
    calc _ ≤ 16 * ((⟨b, P, pr, ν, bands ν⟩ : Ctx).J : ℝ) * (1 + Ex.card) / (1 / (6 * ε) * (Lr / 3)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
      _ = 288 * (ε * (⟨b, P, pr, ν, bands ν⟩ : Ctx).J) * (1 + Ex.card) / Lr := by field_simp; ring
      _ ≤ 288 * (ε * (⟨b, P, pr, ν, bands ν⟩ : Ctx).J) * (7 * Lr ^ ρ) / Lr := by
          apply div_le_div_of_nonneg_right _ hL0.le
          exact mul_le_mul_of_nonneg_left hEx (by positivity)
      _ = 2016 * Lr ^ ρ * (ε * (⟨b, P, pr, ν, bands ν⟩ : Ctx).J) / Lr := by ring
  have hT : ε * (⟨b, P, pr, ν, bands ν⟩ : Ctx).J ≤ ((claim_block_deletion_T (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i).card : ℝ) := hTlow
  have hfac : 0 ≤ Lr ^ ρ / Lr := by positivity
  calc _ ≤ 2016 * Lr ^ ρ * (ε * (⟨b, P, pr, ν, bands ν⟩ : Ctx).J) / Lr + Lr ^ ρ * (ε * (⟨b, P, pr, ν, bands ν⟩ : Ctx).J) / Lr := add_le_add hmain hasy
    _ = 2017 * (Lr ^ ρ / Lr) * (ε * (⟨b, P, pr, ν, bands ν⟩ : Ctx).J) := by ring
    _ ≤ 2017 * (Lr ^ ρ / Lr) * ((claim_block_deletion_T (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i).card : ℝ) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
    _ = _ := by ring


/-- (d2-restricted) PROVED from `claim_block_deletion_restricted_count` and
`claim_block_deletion_avg_count`: for a restricted step the difference `t - t'` of two independent
draws puts mass `≤ C L^ρ / L` on each residue of `⌊L a_0 (t - t')/U⌋ mod L`. -/
theorem claim_block_deletion_step_drawn (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
    ∀ i : Fin (claim_block_deletion_K (cts ν) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (claim_block_deletion_steps (cts ν) (N := N) ℓ D).get i = some p → p.2 ≠ (cts ν).v0 ℓ →
      ∀ k : ZMod (b ^ (cts ν).lexp ℓ),
      ∑ a ∈ claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D i,
        ∑ a' ∈ claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D i,
          claim_block_deletion_π (cts ν) s x M u t t' ℓ ρ D i a *
            claim_block_deletion_π (cts ν) s x M u t t' ℓ ρ D i a' *
            (if (((⌊(b : ℝ) ^ (cts ν).lexp ℓ * ((claim_block_deletion_a (cts ν) s x M u t t'
                (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((cts ν).b : ℝ) ^ (cts ν).B)⌋ : ℤ) :
                  ZMod (b ^ (cts ν).lexp ℓ)) = k) then 1 else 0)
        ≤ C * ((cts ν).L ℓ : ℝ) ^ ρ / ((cts ν).L ℓ : ℝ))) := by
  refine regime_mono b P (claim_block_deletion_restricted_count b hb P hd hlead γ hγ D) ?_
  rintro pr hR ν1 bands hbands
  obtain ⟨ℓ0, hℓ0, HR⟩ := hR ν1 bands hbands
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨C, hC, ν0, HR'⟩ := HR ℓ hℓ hℓ' Nmax ρ hρ hρ'
  refine ⟨C, hC, ν0, fun ν hν N hN s hs x hx M hM u hu t ht t' ht' hp i p hcase hv0 k => ?_⟩
  have hcnt := HR' ν hν N hN s hs x hx M hM u hu t ht t' ht' hp i p hcase hv0
  have hL1 : 1 ≤ b ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).lexp ℓ := Nat.one_le_pow _ _ (by omega)
  have hLr : (0 : ℝ) < ((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ : ℝ) := by exact_mod_cast (show 0 < (⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ from hL1)
  refine claim_block_deletion_avg_count _ _ (fun a ha => by
    unfold claim_block_deletion_π; rw [if_pos ha]) _ (fun a a' => by split_ifs <;> norm_num)
    _ (by positivity) ?_
  intro a' _
  rw [Finset.sum_boole]
  refine le_trans (le_of_eq ?_) (hcnt ((claim_block_deletion_a (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ)
    * (a' : ℝ) / ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).B + ((k.val : ℕ) : ℝ) / ((b ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ)))
  congr 2
  apply Finset.filter_congr
  intro a _
  have hres := claim_block_deletion_res_iff (b ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).lexp ℓ) hL1
    ((claim_block_deletion_a (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).B) k
  have hbL : (b : ℝ) ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).lexp ℓ = ((b ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ) := by push_cast; ring
  rw [hbL, hres]
  have e : (claim_block_deletion_a (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).B
      - ((k.val : ℕ) : ℝ) / ((b ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ)
      = (claim_block_deletion_a (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ) * (a : ℝ) / ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).B
        - ((claim_block_deletion_a (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ) * (a' : ℝ) / ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).B
          + ((k.val : ℕ) : ℝ) / ((b ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ)) := by push_cast; ring
  rw [e]


/-- (d2-step) PROVED from `claim_block_deletion_step_drawn` (restricted steps),
`claim_block_deletion_step_bottom_ct` (bottom steps) and `claim_block_deletion_step_free`
(unrestricted steps; Erdős–Turán with the tests of (9) at `B`). -/
theorem claim_block_deletion_step_density (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
    ∀ i : Fin (claim_block_deletion_K (cts ν) (N := N) ℓ D), ∀ k : ZMod (b ^ (cts ν).lexp ℓ),
      ∑ a ∈ claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D i,
        ∑ a' ∈ claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D i,
          claim_block_deletion_π (cts ν) s x M u t t' ℓ ρ D i a *
            claim_block_deletion_π (cts ν) s x M u t t' ℓ ρ D i a' *
            (if (((⌊(b : ℝ) ^ (cts ν).lexp ℓ * ((claim_block_deletion_a (cts ν) s x M u t t'
                (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((cts ν).b : ℝ) ^ (cts ν).B)⌋ : ℤ) :
                  ZMod (b ^ (cts ν).lexp ℓ)) = k) then 1 else 0)
        ≤ C * ((cts ν).L ℓ : ℝ) ^ ρ / ((cts ν).L ℓ : ℝ))) := by
  refine regime_mono b P (regime_and (claim_block_deletion_step_drawn b hb P hd hlead γ hγ D)
    (regime_and (claim_block_deletion_LY b hb P hd) (claim_block_deletion_Bmem b hb P hd))) ?_
  rintro pr ⟨hS, hLY, hBm⟩ ν1 bands hbands
  obtain ⟨ℓ1, hℓ1, HS⟩ := hS ν1 bands hbands
  refine ⟨min ℓ1 (1 / 100), lt_min hℓ1 (by norm_num), fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  have hℓ1' : ℓ < ℓ1 := lt_of_lt_of_le hℓ' (min_le_left _ _)
  have hℓs : ℓ ≤ 1 / 100 := (lt_of_lt_of_le hℓ' (min_le_right _ _)).le
  obtain ⟨C1, hC1, ν2, HS'⟩ := HS ℓ hℓ hℓ1' Nmax ρ hρ hρ'
  obtain ⟨θ, hθ, νL, HL⟩ := hLY ν1 bands hbands ℓ hℓ (by linarith)
  obtain ⟨νB, HB⟩ := hBm ν1 bands hbands ℓ hℓ
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ θ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hθ).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨ν4, H4⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop ((2 : ℝ) ^ 16))
  refine ⟨max C1 (27 + 34 * (b : ℝ)), by positivity, max (max ν2 νL) (max νB ν4), ?_⟩
  intro ν hν N hN s hs x hx M hM u hu t ht' t' ht'' hp i k
  have hν2 : ν2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνB : νB ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν4 : ν4 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hL1 : (1 : ℝ) ≤ ((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (show 0 < b by omega)
  have hL0 : (0 : ℝ) < ((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ : ℝ) := by linarith
  have hρL : (1 : ℝ) ≤ ((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ : ℝ) ^ ρ := Real.one_le_rpow hL1 hρ.le
  rcases hcase : (claim_block_deletion_steps (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D).get i with _ | p
  · -- the unrestricted step
    obtain ⟨hLX, hYX, hLYr, hl1⟩ := HL ν hνL
    have hBE := (HB ν hνB).2
    have hY16 : (16 : ℝ) ≤ (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y := le_trans (by norm_num) (le_trans (H4 ν hν4) hYX)
    have hY0 : (0 : ℝ) < (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y := by linarith
    have hY1 : (1 : ℝ) ≤ (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y := by linarith
    have hJ1 : 1 ≤ (⟨b, P, pr, ν, bands ν⟩ : Ctx).J := by
      have : 1 ≤ (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y := by exact_mod_cast hY1
      exact Nat.sqrt_pos.2 (by omega)
    have hTi : claim_block_deletion_T (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i =
        (Finset.range (⟨b, P, pr, ν, bands ν⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ)) := by
      unfold claim_block_deletion_T; rw [hcase]; rfl
    set β : ℝ := (claim_block_deletion_a (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ) / ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).B with hβ
    set δ : ℝ := ((⟨b, P, pr, ν, bands ν⟩ : Ctx).Y : ℝ) ^ (-(1 / 4 : ℝ)) with hδ
    have hδ0 : 0 < δ := by positivity
    have htest : ∀ h : ℕ, 1 ≤ h → h ≤ (⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ ^ 100 → δ ≤ dist1 ((h : ℝ) * β) := by
      intro h h1 h2
      have hLc : (1 : ℤ) ≤ ((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ : ℤ) ^ 100 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ (⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ from
        Nat.one_le_pow _ _ (show 0 < b by omega)))
      have h9 := hp 1 (h : ℤ) (by norm_num) (by simpa using hLc) (by simp; omega)
        (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h2) (⟨b, P, pr, ν, bands ν⟩ : Ctx).B hBE (fun _ => false)
      have := h9.1
      rw [Int.cast_natCast] at this
      rw [hβ, ← mul_div_assoc]
      exact this
    have hfree := claim_block_deletion_step_free (b ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).lexp ℓ) (⟨b, P, pr, ν, bands ν⟩ : Ctx).J ((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ ^ 100)
      (Nat.one_le_pow _ _ (show 0 < b by omega)) hJ1 β δ hδ0 htest k
    have hsum_eq : ∑ a ∈ claim_block_deletion_T (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i,
        ∑ a' ∈ claim_block_deletion_T (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i,
          claim_block_deletion_π (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i a *
            claim_block_deletion_π (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i a' *
            (if (((⌊(b : ℝ) ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).lexp ℓ * ((claim_block_deletion_a (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t'
                (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).B)⌋ : ℤ) :
                  ZMod (b ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).lexp ℓ)) = k) then 1 else 0)
        = ∑ a ∈ (Finset.range (⟨b, P, pr, ν, bands ν⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ)),
            ∑ a' ∈ (Finset.range (⟨b, P, pr, ν, bands ν⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ)),
            (((Finset.range (⟨b, P, pr, ν, bands ν⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ *
              (((Finset.range (⟨b, P, pr, ν, bands ν⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ *
              (if (((⌊((b ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ) * (β * ((a - a' : ℤ) : ℝ))⌋ : ℤ) :
                ZMod (b ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).lexp ℓ)) = k) then 1 else 0) := by
      rw [hTi]
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun a' ha' => ?_
      have hπa : claim_block_deletion_π (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i a =
          (((Finset.range (⟨b, P, pr, ν, bands ν⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ := by
        unfold claim_block_deletion_π; rw [hTi, if_pos ha]
      have hπa' : claim_block_deletion_π (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i a' =
          (((Finset.range (⟨b, P, pr, ν, bands ν⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ := by
        unfold claim_block_deletion_π; rw [hTi, if_pos ha']
      rw [hπa, hπa']
      congr 4
      rw [hβ]; push_cast; ring
    rw [hsum_eq]
    refine hfree.trans ?_
    -- asymptotics
    set Lr : ℝ := ((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ : ℝ) with hLr
    have hLrb : ((b ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).lexp ℓ : ℕ) : ℝ) = Lr := rfl
    rw [hLrb]
    have hb1' : (1 : ℝ) < ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) := hb1
    have hLYl : Lr ≤ ((⟨b, P, pr, ν, bands ν⟩ : Ctx).Y : ℝ) ^ ℓ := by
      have hlog : 0 ≤ Real.logb (⟨b, P, pr, ν, bands ν⟩ : Ctx).b (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y := Real.logb_nonneg hb1' hY1
      rw [hLr]; unfold Ctx.L Ctx.lexp; push_cast
      rw [← Real.rpow_natCast]
      calc ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ ((⌊ℓ * Real.logb ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y⌋₊ : ℕ) : ℝ)
          ≤ ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ (ℓ * Real.logb (⟨b, P, pr, ν, bands ν⟩ : Ctx).b (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y) :=
            Real.rpow_le_rpow_of_exponent_le hb1'.le (Nat.floor_le (by positivity))
        _ = ((⟨b, P, pr, ν, bands ν⟩ : Ctx).Y : ℝ) ^ ℓ := by
            rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1'.ne' hY0]
    set q : ℝ := ((⟨b, P, pr, ν, bands ν⟩ : Ctx).Y : ℝ) ^ (1 / 8 : ℝ) with hq
    have hq1 : 1 ≤ q := Real.one_le_rpow hY1 (by norm_num)
    have hq0 : 0 < q := by linarith
    have hYq : ((⟨b, P, pr, ν, bands ν⟩ : Ctx).Y : ℝ) = q ^ 8 := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
    have hδq : δ = (q ^ 2)⁻¹ := by
      rw [hδ, hYq, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
      have e8 : ((8 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
      rw [e8, Real.rpow_neg hq0.le, Real.rpow_natCast]
    have hJq : q ^ 4 / 2 ≤ ((⟨b, P, pr, ν, bands ν⟩ : Ctx).J : ℝ) := by
      have hs : Real.sqrt ((⟨b, P, pr, ν, bands ν⟩ : Ctx).Y : ℝ) = q ^ 4 := by
        rw [hYq, show q ^ 8 = (q ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      have h1 : q ^ 4 < ((⟨b, P, pr, ν, bands ν⟩ : Ctx).J : ℝ) + 1 := by
        have := Real.real_sqrt_lt_nat_sqrt_succ (a := (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y)
        rw [hs] at this
        exact_mod_cast this
      have : (2 : ℝ) ≤ q ^ 4 := by
        have h16 : (16 : ℝ) ≤ q ^ 8 := by rw [← hYq]; exact hY16
        by_contra hlt
        push_neg at hlt
        have hq4 : 0 ≤ q ^ 4 := by positivity
        have : q ^ 8 < 16 := by
          calc q ^ 8 = q ^ 4 * q ^ 4 := by ring
            _ < 2 * 2 := mul_lt_mul'' hlt hlt hq4 hq4
            _ < 16 := by norm_num
        linarith
      linarith
    have hlogH : 1 + Real.log (((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ) ≤ 9 * q := by
      push_cast
      rw [Real.log_pow]
      have h1 : Real.log Lr ≤ ℓ * Real.log (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y := by
        have := Real.log_le_log hL0 hLYl
        rwa [Real.log_rpow hY0] at this
      have h2 : Real.log (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y ≤ 8 * q := by
        have := Real.log_le_rpow_div hY0.le (show (0 : ℝ) < 1 / 8 by norm_num)
        rw [hq]; linarith [show ((⟨b, P, pr, ν, bands ν⟩ : Ctx).Y : ℝ) ^ (1 / 8 : ℝ) / (1 / 8) = 8 * ((⟨b, P, pr, ν, bands ν⟩ : Ctx).Y : ℝ) ^ (1 / 8 : ℝ) by ring]
      have h3 : 0 ≤ Real.log (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y := Real.log_nonneg hY1
      have h4 : ℓ * Real.log (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y ≤ (1 / 100) * Real.log (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y := mul_le_mul_of_nonneg_right hℓs h3
      push_cast
      linarith
    have hLq : Lr ≤ q := by
      calc Lr ≤ ((⟨b, P, pr, ν, bands ν⟩ : Ctx).Y : ℝ) ^ ℓ := hLYl
        _ ≤ q := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
    have hlogpos : 0 ≤ Real.log (((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have t2 : 8 / ((((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ) + 1) ≤ 8 / Lr := by
      apply div_le_div_of_nonneg_left (by norm_num) hL0
      have : Lr ≤ Lr ^ 100 := le_self_pow₀ hL1 (by norm_num)
      push_cast; rw [← hLr]; linarith
    have t3 : (1 + Real.log (((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ)) / ((⟨b, P, pr, ν, bands ν⟩ : Ctx).J * δ) ≤ 18 / Lr := by
      rw [hδq, div_le_div_iff₀ (by positivity) hL0]
      have hJ0 : (0 : ℝ) < (⟨b, P, pr, ν, bands ν⟩ : Ctx).J := by exact_mod_cast hJ1
      have e : ((⟨b, P, pr, ν, bands ν⟩ : Ctx).J : ℝ) * (q ^ 2)⁻¹ ≥ q ^ 2 / 2 := by
        rw [ge_iff_le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        nlinarith
      have : (1 + Real.log (((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ)) * Lr ≤ 9 * q * q := by
        exact mul_le_mul hlogH hLq hL0.le (by positivity)
      nlinarith
    calc 1 / Lr + 8 / ((((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ) + 1) + (1 + Real.log (((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ)) / ((⟨b, P, pr, ν, bands ν⟩ : Ctx).J * δ)
        ≤ 1 / Lr + 8 / Lr + 18 / Lr := by linarith
      _ = 27 / Lr := by ring
      _ ≤ max C1 (27 + 34 * (b : ℝ)) * Lr ^ ρ / Lr := by
          rw [mul_div_assoc, div_eq_mul_one_div 27 Lr]
          have hb0 : (0 : ℝ) ≤ b := by positivity
          apply mul_le_mul (le_trans (by linarith) (le_max_right _ _)) _ (by positivity) (by positivity)
          rw [div_eq_mul_one_div (Lr ^ ρ) Lr]
          exact le_mul_of_one_le_left (by positivity) hρL
  · by_cases h0 : p.2 = (⟨b, P, pr, ν, bands ν⟩ : Ctx).v0 ℓ
    · -- the bottom step
      obtain ⟨hLX, hYX, hLYr, hl1⟩ := HL ν hνL
      have hBE := (HB ν hνB).2
      have hY16 : (2 : ℝ) ^ 16 ≤ (⟨b, P, pr, ν, bands ν⟩ : Ctx).Y := le_trans (H4 ν hν4) hYX
      refine (claim_block_deletion_step_bottom_ct (⟨b, P, pr, ν, bands ν⟩ : Ctx) hb s x M u t t' ℓ ρ D hℓ hℓs hρ hY16 hl1 hBE hp
        i p hcase h0 k).trans ?_
      rw [mul_div_assoc, mul_div_assoc]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) (by positivity)
      show (9 + 34 * (b : ℝ)) ≤ 27 + 34 * (b : ℝ)
      linarith
    · -- restricted steps
      refine (HS' ν hν2 N hN s hs x hx M hM u hu t ht' t' ht'' hp i p hcase h0 k).trans ?_
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- (d2) PROVED from `claim_block_deletion_step_density` (factorization over the independent steps,
`claim_block_deletion_E_prod`) and `claim_block_deletion_Kbound`: INT §8 ¶3 "The integer directions
jointly have density `O_{K'}(L^{K'ρ})` relative to uniform." -/
theorem claim_block_deletion_density (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
    ∀ n : Fin (claim_block_deletion_K (cts ν) (N := N) ℓ D) → ZMod (b ^ (cts ν).lexp ℓ),
      claim_block_deletion_E (claim_block_deletion_T (cts ν) s x M u t t' ℓ ρ D)
          (claim_block_deletion_π (cts ν) s x M u t t' ℓ ρ D)
          (fun h => if claim_block_deletion_nvec b ((cts ν).lexp ℓ) _
              (claim_block_deletion_alpha (cts ν) s x M u t t' h) = n then 1 else 0)
        ≤ C * ((cts ν).L ℓ : ℝ) ^ ((claim_block_deletion_K (cts ν) (N := N) ℓ D : ℝ) * ρ) *
            ((b ^ (cts ν).lexp ℓ : ℕ) : ℝ)⁻¹ ^ (claim_block_deletion_K (cts ν) (N := N) ℓ D))) := by
  refine regime_mono b P (regime_and (claim_block_deletion_step_density b hb P hd hlead γ hγ D)
    (claim_block_deletion_Kbound b hb P hd)) ?_
  rintro pr ⟨hS, hK⟩ ν1 bands hbands
  obtain ⟨ℓ0, hℓ0, HS⟩ := hS ν1 bands hbands
  have HK := hK ν1 bands hbands
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨C0, hC0, ν0, HS'⟩ := HS ℓ hℓ hℓ' Nmax ρ hρ hρ'
  obtain ⟨E0, νK, HK'⟩ := HK ℓ hℓ
  set Kmax := 2 ^ Nmax * E0 + D + 2 with hKmax
  refine ⟨(max C0 1) ^ Kmax, by positivity, max ν0 νK, ?_⟩
  intro ν hν N hN s hs x hx M hM u hu t ht t' ht' hp n
  have hstep := HS' ν (le_trans (le_max_left _ _) hν) N hN s hs x hx M hM u hu t ht t' ht' hp
  have hE0 := HK' ν (le_trans (le_max_right _ _) hν)
  have hKle : claim_block_deletion_K (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D ≤ Kmax := by
    have h4 : 2 ^ N * ((⟨b, P, pr, ν, bands ν⟩ : Ctx).endpts ℓ).card ≤ 2 ^ Nmax * E0 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
    calc claim_block_deletion_K (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D
        ≤ 2 ^ N * ((⟨b, P, pr, ν, bands ν⟩ : Ctx).endpts ℓ).card + D + 2 :=
          claim_block_deletion_K_le (⟨b, P, pr, ν, bands ν⟩ : Ctx) N ℓ D
      _ ≤ 2 ^ Nmax * E0 + D + 2 := by omega
      _ = Kmax := hKmax.symm
  -- the indicator of the direction vector is a product of one-coordinate indicators
  obtain ⟨F, hF⟩ : ∃ F : Fin (claim_block_deletion_K (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D) → ℤ → ℝ, F = fun i (c : ℤ) =>
      if (((⌊(b : ℝ) ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).lexp ℓ * ((claim_block_deletion_a (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' (fun _ => false) : ℝ)
        * ((c : ℤ) : ℝ) / ((⟨b, P, pr, ν, bands ν⟩ : Ctx).b : ℝ) ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).B)⌋ : ℤ) : ZMod (b ^ (⟨b, P, pr, ν, bands ν⟩ : Ctx).lexp ℓ)) = n i) then (1 : ℝ) else 0 :=
    ⟨_, rfl⟩
  have hind : (fun h : Fin (claim_block_deletion_K (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D) → ℤ =>
      if claim_block_deletion_nvec b ((⟨b, P, pr, ν, bands ν⟩ : Ctx).lexp ℓ) _
          (claim_block_deletion_alpha (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' h) = n then (1 : ℝ) else 0)
      = fun h => ∏ i, F i (h i) := by
    funext h
    rw [hF]
    by_cases heq : claim_block_deletion_nvec b ((⟨b, P, pr, ν, bands ν⟩ : Ctx).lexp ℓ) _
        (claim_block_deletion_alpha (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' h) = n
    · rw [if_pos heq]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      have := congrFun heq i
      simp only [claim_block_deletion_nvec, claim_block_deletion_alpha] at this
      simp only
      rw [if_pos this]
    · rw [if_neg heq]
      symm
      obtain ⟨i, hi⟩ : ∃ i, claim_block_deletion_nvec b ((⟨b, P, pr, ν, bands ν⟩ : Ctx).lexp ℓ) _
          (claim_block_deletion_alpha (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' h) i ≠ n i := by
        by_contra hall; push_neg at hall; exact heq (funext hall)
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [claim_block_deletion_nvec, claim_block_deletion_alpha] at hi
      simp only
      rw [if_neg hi]
  rw [hind, claim_block_deletion_E_prod]
  set Lr : ℝ := ((⟨b, P, pr, ν, bands ν⟩ : Ctx).L ℓ : ℝ) with hLr
  have hL1 : (1 : ℝ) ≤ Lr := by
    rw [hLr]; exact_mod_cast Nat.one_le_pow _ _ (show 0 < b by omega)
  have hL0 : (0 : ℝ) < Lr := by linarith
  have hC1 : (1 : ℝ) ≤ max C0 1 := le_max_right _ _
  have hfac : ∀ i : Fin (claim_block_deletion_K (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D), ∑ a ∈ claim_block_deletion_T (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i,
      ∑ a' ∈ claim_block_deletion_T (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i,
        claim_block_deletion_π (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i a *
          claim_block_deletion_π (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i a' * F i (a - a')
        ≤ max C0 1 * (Lr ^ ρ / Lr) := by
    intro i
    rw [hF]
    refine (hstep i (n i)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hnn : ∀ i : Fin (claim_block_deletion_K (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D), 0 ≤ ∑ a ∈ claim_block_deletion_T (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i,
      ∑ a' ∈ claim_block_deletion_T (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i,
        claim_block_deletion_π (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i a *
          claim_block_deletion_π (⟨b, P, pr, ν, bands ν⟩ : Ctx) s x M u t t' ℓ ρ D i a' * F i (a - a') := by
    intro i
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun a' _ => ?_
    refine mul_nonneg (mul_nonneg (claim_block_deletion_π_nonneg _ _ _ _ _ _ _ _ _ _ _ _)
      (claim_block_deletion_π_nonneg _ _ _ _ _ _ _ _ _ _ _ _)) ?_
    rw [hF]; simp only; split_ifs <;> norm_num
  have hpowL : (Lr ^ ρ) ^ (claim_block_deletion_K (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D) = Lr ^ (((claim_block_deletion_K (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D) : ℝ) * ρ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, mul_comm]
  calc _ ≤ ∏ _i : Fin (claim_block_deletion_K (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D), max C0 1 * (Lr ^ ρ / Lr) :=
        Finset.prod_le_prod₀ (fun i _ => hnn i) (fun i _ => hfac i)
    _ = (max C0 1) ^ (claim_block_deletion_K (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D) * (Lr ^ (((claim_block_deletion_K (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D) : ℝ) * ρ) * (Lr⁻¹) ^ (claim_block_deletion_K (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, div_eq_mul_inv, mul_pow,
          hpowL]
    _ ≤ (max C0 1) ^ Kmax * (Lr ^ (((claim_block_deletion_K (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D) : ℝ) * ρ) * (Lr⁻¹) ^ (claim_block_deletion_K (⟨b, P, pr, ν, bands ν⟩ : Ctx) (N := N) ℓ D)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 hKle) (by positivity)
    _ = _ := by
        rw [hLr]; unfold Ctx.L; push_cast; ring

/-- bookkeeping (PROVED): `J ≥ 1` and `J/Y` is power-small (`Y ≥ X^θ` by `claim_L_growth`). -/
theorem claim_block_deletion_JY (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        1 ≤ (cts ν).J ∧ ((cts ν).J : ℝ) / (cts ν).Y ≤ C * ((b : ℝ) ^ ν) ^ (-c))) := by
  refine regime_mono b P (claim_L_growth b hb P hd) ?_
  intro pr h ν1 bands hbands
  obtain ⟨θ, hθ, ν0, H⟩ := h ν1 bands hbands 1 one_pos
  refine ⟨θ / 2, by positivity, 1, zero_le_one, max ν0 1, fun ν hν => ?_⟩
  have hν0 : ν0 ≤ ν := le_trans (le_max_left _ _) hν
  have hν1 : 1 ≤ ν := le_trans (le_max_right _ _) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 < X := one_lt_pow₀ hb1 (by omega)
  have hXθ : 1 < X ^ θ := Real.one_lt_rpow hX1 hθ
  have hL := H ν hν0
  beta_reduce at hL ⊢
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hY1 : 1 ≤ ct.Y := by
    by_contra hY
    have hY0 : ct.Y = 0 := by omega
    have : (ct.L 1 : ℝ) = 1 := by
      simp [Ctx.L, Ctx.lexp, hY0]
    rw [this] at hL
    linarith
  have hYr : (1 : ℝ) ≤ ct.Y := by exact_mod_cast hY1
  have hLY : (ct.L 1 : ℝ) ≤ ct.Y := by
    have hlog : 0 ≤ Real.logb b ct.Y := Real.logb_nonneg hb1 hYr
    unfold Ctx.L Ctx.lexp
    push_cast
    rw [← Real.rpow_natCast]
    calc (b : ℝ) ^ ((⌊1 * Real.logb (ct.b : ℝ) ct.Y⌋₊ : ℕ) : ℝ)
        ≤ (b : ℝ) ^ (Real.logb b ct.Y) := by
          refine Real.rpow_le_rpow_of_exponent_le hb1.le ?_
          rw [one_mul]; exact Nat.floor_le hlog
      _ = ct.Y := Real.rpow_logb (by linarith) hb1.ne' (by linarith)
  have hYX : X ^ θ ≤ ct.Y := hL.trans hLY
  refine ⟨Nat.sqrt_pos.2 (by omega), ?_⟩
  have hsq : ((ct.J : ℕ) : ℝ) ≤ Real.sqrt ct.Y := Real.nat_sqrt_le_real_sqrt
  have hsY : 0 < Real.sqrt ct.Y := Real.sqrt_pos.2 (by linarith)
  have hXs : X ^ (θ / 2) ≤ Real.sqrt ct.Y := by
    rw [show θ / 2 = θ * (1 / 2) by ring, Real.rpow_mul (by linarith), ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hYX
  have hXs0 : 0 < X ^ (θ / 2) := by positivity
  calc ((ct.J : ℕ) : ℝ) / ct.Y ≤ Real.sqrt ct.Y / ct.Y := by gcongr
    _ = (Real.sqrt ct.Y)⁻¹ := by
        rw [div_eq_iff (by linarith)]
        field_simp
        rw [Real.sq_sqrt (by linarith)]
    _ ≤ (X ^ (θ / 2))⁻¹ := inv_anti₀ hXs0 hXs
    _ = 1 * X ^ (-(θ / 2)) := by rw [Real.rpow_neg (by linarith), one_mul]


/-- `claim_block_deletion` with `tmean` replaced by `tAff`; PROVED from the sub-lemmas. -/
theorem claim_block_deletion_core (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∃ Kmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
        (cts ν).SchedOK s →
        ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
        ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            (claim_block_deletion_tAff (cts ν) s γ Rp x M u t t') ^ (2 ^ K')
              ≤ C * ((cts ν).L ℓ : ℝ) ^ ((K' : ℝ) * ρ) *
                  ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
                    cubeCarry b hb γ ((cts ν).lexp ℓ) K' (fun ω => (κ ω : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c))) := by
  refine regime_mono b P (regime_and (claim_block_deletion_delete b hb P hd hlead γ hγ D)
    (regime_and (claim_block_deletion_uniform b hb P hd hlead γ hγ D)
    (regime_and (claim_block_deletion_density b hb P hd hlead γ hγ D)
    (regime_and (claim_block_deletion_JY b hb P hd) (claim_block_deletion_Kbound b hb P hd))))) ?_
  rintro pr ⟨hA, hU, hDn, hJY, hKb⟩ ν1 bands hbands
  obtain ⟨ℓa, hℓa, HA⟩ := hA ν1 bands hbands
  obtain ⟨ℓu, hℓu, HU⟩ := hU ν1 bands hbands
  obtain ⟨ℓd, hℓd, HD⟩ := hDn ν1 bands hbands
  obtain ⟨cJ, hcJ, CJ, hCJ, νJ, HJ⟩ := hJY ν1 bands hbands
  have HK := hKb ν1 bands hbands
  refine ⟨min (min ℓa ℓu) ℓd, lt_min (lt_min hℓa hℓu) hℓd, fun ℓ hℓ hℓ' Nmax => ?_⟩
  have hℓa' : ℓ < ℓa := lt_of_lt_of_le hℓ' (le_trans (min_le_left _ _) (min_le_left _ _))
  have hℓu' : ℓ < ℓu := lt_of_lt_of_le hℓ' (le_trans (min_le_left _ _) (min_le_right _ _))
  have hℓd' : ℓ < ℓd := lt_of_lt_of_le hℓ' (min_le_right _ _)
  obtain ⟨E0, νK, HK'⟩ := HK ℓ hℓ
  refine ⟨2 ^ Nmax * E0 + D + 2, fun ρ hρ hρ' => ?_⟩
  obtain ⟨ca, hca, Ca, hCa, νa, HA'⟩ := HA ℓ hℓ hℓa' Nmax ρ hρ hρ'
  obtain ⟨cu, hcu, Cu, hCu, νu, HU'⟩ := HU ℓ hℓ hℓu' Nmax ρ hρ hρ'
  obtain ⟨Cd, hCd, νd, HD'⟩ := HD ℓ hℓ hℓd' Nmax ρ hρ hρ'
  set Kmax := 2 ^ Nmax * E0 + D + 2 with hKmax
  set c := min cJ (min ca cu) with hc
  have hc0 : 0 < c := lt_min hcJ (lt_min hca hcu)
  refine ⟨c, hc0, Cd + (Ca + Cu + 2 ^ Kmax * (10 * CJ)), by positivity,
    max (max νJ νK) (max νa (max νu νd)), ?_⟩
  intro ν hν Rp hRp N hN s hs x hx M hM u hu t ht t' ht' hp
  beta_reduce
  have hνJ : νJ ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνK : νK ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνa : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνu : νu ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνd : νd ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  obtain ⟨hJ1, hJY'⟩ := HJ ν hνJ
  have hE0 := HK' ν hνK
  set K' := claim_block_deletion_K ct (N := N) ℓ D with hK'
  have hK1 : D + 2 ≤ K' := claim_block_deletion_K_ge ct N ℓ D
  have hKle : K' ≤ Kmax := by
    have h1 := claim_block_deletion_K_le ct N ℓ D
    have h2 : 2 ^ N * (ct.endpts ℓ).card ≤ 2 ^ Nmax * E0 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
    omega
  refine ⟨K', by omega, hKle, ?_⟩
  rw [claim_block_deletion_tAff_eq]
  set T := claim_block_deletion_T ct s x M u t t' ℓ ρ D with hT
  set π := claim_block_deletion_π ct s x M u t t' ℓ ρ D with hπ
  have hπ0 : ∀ i τ, 0 ≤ π i τ := claim_block_deletion_π_nonneg ct s x M u t t' ℓ ρ D
  have hπ1 : ∀ i, ∑ τ ∈ T i, π i τ = 1 := claim_block_deletion_π_sum ct s x M u t t' ℓ ρ D hJ1
  have hTb : ∀ i, ∀ τ ∈ T i, |τ| ≤ ct.J := fun i =>
    claim_block_deletion_Tstep_bound ct s x M u t t' ℓ ρ _
  have hJleY : ct.J ≤ ct.Y := Nat.sqrt_le_self _
  have hY1 : 1 ≤ ct.Y := le_trans hJ1 hJleY
  set F := claim_block_deletion_F ct s x M u t t' γ Rp with hF
  set F0 := claim_block_deletion_F0 ct s x M u t t' γ with hF0
  set g := claim_block_deletion_g ct s x M u t t' γ ℓ with hg
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  -- (vdC)
  have hvdc := claim_block_deletion_vdc ct.Y hY1 ct.J K' T π hπ0 hπ1 hTb F
    (claim_block_deletion_F_norm ct s x M u t t' γ Rp)
  -- (b) polynomial phase
  have hdeg : (claim_block_deletion_Spoly ct s x M u t t' Rp).degree < K' := by
    refine Polynomial.degree_le_natDegree.trans_lt ?_
    have := (claim_block_deletion_Spoly_deg ct s x M u t t' Rp).trans hRp
    exact_mod_cast (show (claim_block_deletion_Spoly ct s x M u t t' Rp).natDegree < K' by omega)
  have hFe : F = fun y : ℤ => Spec.e ((claim_block_deletion_Spoly ct s x M u t t' Rp).eval (y : ℝ)) * F0 y :=
    funext fun y => claim_block_deletion_F_eq ct s x M u t t' γ Rp y
  have hpoly : ∀ h, claim_block_deletion_cube K' h F = claim_block_deletion_cube K' h F0 := by
    intro h; rw [hFe]; exact claim_block_deletion_poly K' h _ hdeg F0
  have h1 : claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h F)‖)
      = claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h F0)‖) := by
    simp only [hpoly]
  -- (a)
  have h2 : claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h F0)‖)
      ≤ claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h g)‖)
        + Ca * X ^ (-ca) := by
    rw [← claim_block_deletion_E_const T π hπ1]
    exact claim_block_deletion_E_mono T π hπ0 _ _ fun τ hτ τ' hτ' =>
      HA' ν hνa N hN s hs x hx M hM u hu t ht t' ht' hp τ hτ τ' hτ'
  -- (c)
  have h3 : claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h g)‖)
      ≤ claim_block_deletion_E T π (fun h => ‖claim_block_deletion_Phi b γ (ct.lexp ℓ) K'
          (claim_block_deletion_alpha ct s x M u t t' h)‖) + Cu * X ^ (-cu) := by
    rw [← claim_block_deletion_E_const T π hπ1]
    exact claim_block_deletion_E_mono T π hπ0 _ _ fun τ hτ τ' hτ' =>
      HU' ν hνu N hN s hs x hx M hM u hu t ht t' ht' hp τ hτ τ' hτ'
  -- (d)
  have : NeZero (b ^ ct.lexp ℓ) := ⟨pow_ne_zero _ (by omega)⟩
  have h4 := claim_block_deletion_d b hb γ (ct.lexp ℓ) K' T π hπ0
    (claim_block_deletion_alpha ct s x M u t t') (Cd * (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ))
    (HD' ν hνd N hN s hs x hx M hM u hu t ht t' ht' hp)
  -- errors
  have hr0 : (0 : ℝ) ≤ (ct.J : ℝ) / ct.Y := by positivity
  have hr1 : (ct.J : ℝ) / ct.Y ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hY1)]; exact_mod_cast hJleY
  have herr : 2 ^ K' * (6 * (ct.J : ℝ) / ct.Y + 4 * ((ct.J : ℝ) / ct.Y) ^ 2)
      ≤ 2 ^ Kmax * (10 * CJ) * X ^ (-cJ) := by
    have e1 : 6 * (ct.J : ℝ) / ct.Y + 4 * ((ct.J : ℝ) / ct.Y) ^ 2 ≤ 10 * ((ct.J : ℝ) / ct.Y) := by
      rw [mul_div_assoc]; nlinarith
    have e2 : (2 : ℝ) ^ K' ≤ 2 ^ Kmax := pow_le_pow_right₀ (by norm_num) hKle
    calc _ ≤ (2 : ℝ) ^ Kmax * (10 * ((ct.J : ℝ) / ct.Y)) :=
          mul_le_mul e2 e1 (by positivity) (by positivity)
      _ ≤ 2 ^ Kmax * (10 * (CJ * X ^ (-cJ))) := by gcongr
      _ = _ := by ring
  have hXc : ∀ c' : ℝ, c ≤ c' → X ^ (-c') ≤ X ^ (-c) := fun c' h =>
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXa := hXc ca (le_trans (min_le_right _ _) (min_le_left _ _))
  have hXu := hXc cu (le_trans (min_le_right _ _) (min_le_right _ _))
  have hXJ := hXc cJ (min_le_left _ _)
  have hSig : 0 ≤ (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
      cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun κ _ =>
      claim_block_deletion_cubeCarry_nonneg b hb γ _ _ _)
  have hXp : 0 ≤ X ^ (-c) := by positivity
  have hCa0 : 0 ≤ Ca * X ^ (-ca) := by positivity
  have hCu0 : 0 ≤ Cu * X ^ (-cu) := by positivity
  have k1 : Ca * X ^ (-ca) ≤ Ca * X ^ (-c) := mul_le_mul_of_nonneg_left hXa hCa
  have k2 : Cu * X ^ (-cu) ≤ Cu * X ^ (-c) := mul_le_mul_of_nonneg_left hXu hCu
  have k3 : 2 ^ Kmax * (10 * CJ) * X ^ (-cJ) ≤ 2 ^ Kmax * (10 * CJ) * X ^ (-c) :=
    mul_le_mul_of_nonneg_left hXJ (by positivity)
  have k4 : Cd * ((ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
      cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ))) ≤
      (Cd + (Ca + Cu + 2 ^ Kmax * (10 * CJ))) * ((ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) *
        ∑ κ : (Fin K' → Bool) → Fin (K' + 1), cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ))) :=
    mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ Ca + Cu + 2 ^ Kmax * (10 * CJ) by positivity]) hSig
  have k5 : (Ca + Cu + 2 ^ Kmax * (10 * CJ)) * X ^ (-c) ≤
      (Cd + (Ca + Cu + 2 ^ Kmax * (10 * CJ))) * X ^ (-c) :=
    mul_le_mul_of_nonneg_right (by linarith) hXp
  rw [h1] at hvdc
  calc ‖avg ct.Y F‖ ^ (2 ^ K')
      ≤ Cd * (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
          cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ))
        + Ca * X ^ (-ca) + Cu * X ^ (-cu) + 2 ^ Kmax * (10 * CJ) * X ^ (-cJ) := by linarith
    _ ≤ _ := by nlinarith

theorem claim_block_deletion_proof (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∃ Kmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
        (cts ν).SchedOK s →
        ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
        ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s, (cts ν).pass9 s ℓ x M u t t' →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            ((cts ν).tmean s γ Rp x M u t t') ^ (2 ^ K')
              ≤ C * ((cts ν).L ℓ : ℝ) ^ ((K' : ℝ) * ρ) *
                  ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
                    cubeCarry b hb γ ((cts ν).lexp ℓ) K' (fun ω => (κ ω : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c))) := by
  refine regime_mono b P (claim_block_deletion_core b hb P hd hlead γ hγ D) ?_
  intro pr h ν1 bands hbands
  obtain ⟨ℓ0, hℓ0, H⟩ := h ν1 bands hbands
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨Kmax, H2⟩ := H ℓ hℓ hℓ' Nmax
  refine ⟨Kmax, fun ρ hρ hρ' => ?_⟩
  obtain ⟨c, hc, C, hC, ν0, H3⟩ := H2 ρ hρ hρ'
  refine ⟨c, hc, C, hC, ν0, fun ν hν Rp hRp N hN s hs x hx M hM u hu t ht t' ht' hp => ?_⟩
  rw [claim_block_deletion_tmean _ hb]
  exact H3 ν hν Rp hRp N hN s hs x hx M hM u hu t ht t' ht' hp

example : type_of% @claim_block_deletion_proof = type_of% @claim_block_deletion := rfl

end H4.Int
