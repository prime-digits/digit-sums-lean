import Mathlib

set_option maxRecDepth 100000

/-!
# Paper 1 v4.6, Section 5 — `prop:high-full` Repaired Module (Q11751)

Repairs all frozen-spec hypothesis defects identified by the Q11751 audit of
`Q11698/out/HighFullMain.lean` against Duet A's `/Users/martin/gemini-app-work/lean-A-1218-src`:

1. **`Lem_JointRecurrence_DuetA`**: Aligned verbatim with Duet A's proved
   `DigitSums.H1.joint_recurrence` (visible in `FullLevelJoint.lean:66-88`), restoring:
   - `BadSet` with dyadic intervals `(D, 2D]`, `(R, 2R]`, and integer shift `h : ℤ ∈ [h0, h0 + H]`,
   - existential threshold `∃ T0 : ℝ, ∀ T ≥ T0`,
   - range hypotheses `1 ≤ g`, `(g : ℝ) ≤ T`, `T ^ 200 ≤ H`, `0 < E`, `T ^ 200 ≤ E⁻¹`, `1 ≤ D`, `1 ≤ R`,
   - exact constants `c_joint = 1`, `C_joint = 1`.
   Proves `high_bad_tuple_count_bound_repaired` at full Paper 1 strength.
2. **`Lem_SamplerColumn_1Slope_Repaired`**: Aligned with Duet A's `ColumnCS.row_bound`
   (`ColumnFinal.lean`), restoring:
   - `q`-dependent exceptional slope set `∀ q ∈ Qset, ∃ E_exc ⊆ Aset, ...` (since progression
     step `q` gives effective slope `a q`),
   - explicit mass factor `M_E` on the main sampler bound,
   - explicit additive short-piece error `C_short * L_p * M0` (Duet A's `2^{3l} L_p M0`).
   Proves `high_typeI_box_from_sampler_column_repaired` at full Paper 1 strength.
3. **`Lem_SamplerColumn_2Slope_Repaired`**: Aligned with Duet A's `ColumnFinalTypeII.pair_good`,
   restoring the mass factor `M_E ^ 2` and additive short-piece error `C_short * L_p * M0 ^ 2`.
   Proves `high_typeII_dispersion_from_sampler_column_repaired` at full Paper 1 strength.
4. **`prop_high_full_vaughan_assembly_repaired`**: Complete non-hollow assembly combining
   unconditional Vaughan's identity (`vaughan_identity_exact`), `vaughan_small_delta_bound`,
   `well_factorable_norm_le_tau`, and the repaired 1-slope and 2-slope bounds.
-/

open scoped BigOperators Classical ArithmeticFunction
open Complex Real Finset

noncomputable section

namespace DigitSums.H1.Q11751.HighFullRepaired

/-! ## Section 1: Core Definitions & Unconditional Foundations -/

/-- Distance to the nearest integer `‖x‖_{\mathbb{R}/\mathbb{Z}}` (matches Duet A's `Spec.dnint`). -/
def dnint (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- Dyadic interval `(X, 2X] ∩ ℕ` (matches Duet A's `Spec.dy`). -/
def dy (X : ℝ) : Set ℕ := {n : ℕ | X < (n : ℝ) ∧ (n : ℝ) ≤ 2 * X}

lemma abs_le_dnint_of_abs_le_half {y : ℝ} (hy : |y| ≤ 1 / 2) : |y| ≤ dnint y := by
  unfold dnint
  set z := round y
  by_cases hz : z = 0
  · simp [hz]
  · have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
      have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz
      exact_mod_cast this
    have : |(z : ℝ)| - |y| ≤ |y - z| := by
      have := abs_sub_abs_le_abs_sub (z : ℝ) y
      rwa [abs_sub_comm] at this
    linarith

/-- General discrepancy `Δ_{f, F}(I; q, a)` on a finite integer set `I ⊆ ℕ`. -/
def Delta_gen (f F : ℕ → ℂ) (I : Finset ℕ) (q a : ℕ) : ℂ :=
  (∑ m ∈ I.filter (fun m => m % q = a % q), f m * F m) -
    ((q.totient : ℂ))⁻¹ *
      ∑ m ∈ I.filter (fun m => Nat.Coprime m q), f m * F m

/-- Von Mangoldt discrepancy `Δ_F(I; q, a) := Δ_{Λ, F}(I; q, a)`. -/
def Delta_Lambda (F : ℕ → ℂ) (I : Finset ℕ) (q a : ℕ) : ℂ :=
  Delta_gen (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) F I q a

/-- `k`-fold divisor function `τ_k(n)`. -/
def tau : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then 1 else 0
  | k + 1, n => ∑ d ∈ n.divisors, tau k d

lemma tau_zero_apply (n : ℕ) : tau 0 n = if n = 1 then 1 else 0 := rfl
lemma tau_succ_apply (k n : ℕ) : tau (k + 1) n = ∑ d ∈ n.divisors, tau k d := rfl
lemma tau_zero_of_zero (k : ℕ) : tau k 0 = 0 := by
  induction k with
  | zero => simp [tau]
  | succ k _ => simp [tau]

theorem tau_dirichlet_conv (a b n : ℕ) :
    ∑ d ∈ n.divisors, tau a d * tau b (n / d) = tau (a + b) n := by
  induction b generalizing n with
  | zero =>
    rw [add_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [tau_zero_of_zero]
    · have h1 : ∀ d ∈ n.divisors, tau a d * tau 0 (n / d) = if d = n then tau a n else 0 := by
        intro d hd
        have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        rw [tau_zero_apply]
        by_cases hdn : d = n
        · subst hdn; simp [Nat.div_self hd_pos]
        · have hne : n / d ≠ 1 := by
            intro hdiv
            have := Nat.mul_div_cancel' hd_dvd
            rw [hdiv, mul_one] at this
            exact hdn this
          simp [hdn, hne]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
      simp [Nat.mem_divisors, hn.ne']
  | succ b ih =>
    rw [← Nat.add_assoc, tau_succ_apply]
    simp_rw [tau_succ_apply b]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp_rw [Finset.mul_sum]
      have hRHS : ∑ m ∈ n.divisors, tau (a + b) m =
          ∑ m ∈ n.divisors, ∑ d ∈ m.divisors, tau a d * tau b (m / d) :=
        Finset.sum_congr rfl fun m _ => (ih m).symm
      rw [hRHS]
      rw [← Finset.sum_sigma n.divisors (fun x => (n / x).divisors) (fun p => tau a p.1 * tau b p.2),
        ← Finset.sum_sigma n.divisors (fun m => m.divisors) (fun p => tau a p.2 * tau b (p.1 / p.2))]
      refine Finset.sum_bij (fun p _ => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
        rcases hp with ⟨⟨hd_dvd, _⟩, ⟨he_dvd, _⟩⟩
        have hpos : 0 < p.1 * p.2 := Nat.mul_pos (Nat.pos_of_dvd_of_pos hd_dvd hn)
          (Nat.pos_of_dvd_of_pos he_dvd (Nat.div_pos (Nat.le_of_dvd hn hd_dvd)
            (Nat.pos_of_dvd_of_pos hd_dvd hn)))
        refine ⟨⟨?_, hn.ne'⟩, ⟨dvd_mul_right p.1 p.2, hpos.ne'⟩⟩
        have h1 : p.1 * p.2 ∣ p.1 * (n / p.1) := Nat.mul_dvd_mul_left p.1 he_dvd
        rwa [Nat.mul_div_cancel' hd_dvd] at h1
      · rintro ⟨d1, e1⟩ hp1 ⟨d2, e2⟩ hp2 heq
        simp only [Finset.mem_sigma, Nat.mem_divisors] at hp1 hp2
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨hmul, rfl⟩
        have hd_pos : 0 < d1 := Nat.pos_of_dvd_of_pos hp1.1.1 hn
        have he : e1 = e2 := Nat.eq_of_mul_eq_mul_left hd_pos hmul
        subst he; rfl
      · rintro ⟨m, d⟩ hmd
        simp only [Finset.mem_sigma, Nat.mem_divisors] at hmd
        rcases hmd with ⟨⟨hm_dvd, _⟩, ⟨hd_dvd, hm_ne⟩⟩
        refine ⟨⟨d, m / d⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Nat.mem_divisors]
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hm_ne)
          have hdn : d ∣ n := hd_dvd.trans hm_dvd
          refine ⟨⟨hdn, hn.ne'⟩, ⟨?_, (Nat.div_pos (Nat.le_of_dvd hn hdn) hd_pos).ne'⟩⟩
          obtain ⟨k, hk⟩ := hm_dvd
          have h1 : n = d * ((m / d) * k) := by
            rw [← mul_assoc, Nat.mul_div_cancel' hd_dvd, ← hk]
          have hdiv : n / d = (m / d) * k := by
            rw [h1, Nat.mul_div_right _ hd_pos]
          exact ⟨k, hdiv⟩
        · simp [Nat.mul_div_cancel' hd_dvd]
      · rintro ⟨d, e⟩ hp
        simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hp.1.1 hn
        rw [Nat.mul_div_right e hd_pos]

def IsWellFactorable (lam : ℕ → ℂ) (Q0 : ℝ) (C0 : ℕ) : Prop :=
  ∀ R S : ℝ, 1 ≤ R → 1 ≤ S → R * S = Q0 →
    ∃ γ η : ℕ → ℂ,
      (∀ r : ℕ, r = 0 ∨ (R < (r : ℝ)) → γ r = 0) ∧
      (∀ s : ℕ, s = 0 ∨ (S < (s : ℝ)) → η s = 0) ∧
      (∀ r, ‖γ r‖ ≤ (tau C0 r : ℝ)) ∧
      (∀ s, ‖η s‖ ≤ (tau C0 s : ℝ)) ∧
      (∀ q, lam q = ∑ d ∈ q.divisors, γ d * η (q / d))

theorem well_factorable_norm_le_tau {lam : ℕ → ℂ} {Q0 : ℝ} {C0 : ℕ}
    (hQ0 : 1 ≤ Q0) (hwf : IsWellFactorable lam Q0 C0) (q : ℕ) :
    ‖lam q‖ ≤ (tau (2 * C0) q : ℝ) := by
  obtain ⟨γ, η, _, _, hγ, hη, hconv⟩ := hwf Q0 1 hQ0 le_rfl (mul_one Q0)
  rw [hconv q]
  calc ‖∑ d ∈ q.divisors, γ d * η (q / d)‖
      ≤ ∑ d ∈ q.divisors, ‖γ d * η (q / d)‖ := norm_sum_le _ _
    _ = ∑ d ∈ q.divisors, ‖γ d‖ * ‖η (q / d)‖ := by simp_rw [norm_mul]
    _ ≤ ∑ d ∈ q.divisors, (tau C0 d : ℝ) * (tau C0 (q / d) : ℝ) :=
        Finset.sum_le_sum fun d _ => mul_le_mul (hγ d) (hη (q / d)) (norm_nonneg _) (Nat.cast_nonneg _)
    _ = ((∑ d ∈ q.divisors, tau C0 d * tau C0 (q / d) : ℕ) : ℝ) := by push_cast; rfl
    _ = (tau (C0 + C0) q : ℝ) := by rw [tau_dirichlet_conv]
    _ = (tau (2 * C0) q : ℝ) := by rw [two_mul]

/-- Unconditional Vaughan's identity components (`ArithmeticFunction ℝ`). -/
def muLe (U : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n ≤ U then (ArithmeticFunction.moebius n : ℝ) else 0
  map_zero' := by simp

def muGt (U : ℕ) : ArithmeticFunction ℝ where
  toFun n := if U < n then (ArithmeticFunction.moebius n : ℝ) else 0
  map_zero' := by simp

def lamLe (V : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n ≤ V then ArithmeticFunction.vonMangoldt n else 0
  map_zero' := by simp

def lamGt (V : ℕ) : ArithmeticFunction ℝ where
  toFun n := if V < n then ArithmeticFunction.vonMangoldt n else 0
  map_zero' := by simp

def muReal : ArithmeticFunction ℝ where
  toFun n := (ArithmeticFunction.moebius n : ℝ)
  map_zero' := by simp

lemma muLe_add_muGt (U : ℕ) : muLe U + muGt U = muReal := by
  ext n
  change (if n ≤ U then (ArithmeticFunction.moebius n : ℝ) else 0) +
    (if U < n then (ArithmeticFunction.moebius n : ℝ) else 0) =
    (ArithmeticFunction.moebius n : ℝ)
  split_ifs <;> first | omega | simp

lemma lamLe_add_lamGt (V : ℕ) : lamLe V + lamGt V = ArithmeticFunction.vonMangoldt := by
  ext n
  change (if n ≤ V then ArithmeticFunction.vonMangoldt n else 0) +
    (if V < n then ArithmeticFunction.vonMangoldt n else 0) =
    ArithmeticFunction.vonMangoldt n
  split_ifs <;> first | omega | simp

lemma muReal_mul_zeta : muReal * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = 1 := by
  ext n
  have hZ := ArithmeticFunction.moebius_mul_coe_zeta
  have hZn : ((ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n : ℝ) =
      ((1 : ArithmeticFunction ℤ) n : ℝ) := by rw [hZ]
  rw [ArithmeticFunction.mul_apply] at hZn ⊢
  push_cast at hZn
  simpa [muReal, ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] using hZn

def vaughanSmall (V : ℕ) (m : ℕ) : ℂ := ((lamLe V m : ℝ) : ℂ)

def vaughanTypeI (U V : ℕ) (m : ℕ) : ℂ :=
  (((muLe U * (ArithmeticFunction.vonMangoldt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) -
    muLe U * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamLe V) m : ℝ) : ℂ)

def vaughanTypeII (U V : ℕ) (m : ℕ) : ℂ :=
  (((muGt U * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamGt V)) m : ℝ) : ℂ)

theorem vaughan_identity_exact (U V m : ℕ) :
    (ArithmeticFunction.vonMangoldt m : ℂ) =
      vaughanSmall V m + vaughanTypeI U V m + vaughanTypeII U V m := by
  unfold vaughanSmall vaughanTypeI vaughanTypeII
  norm_cast
  have hfun : ArithmeticFunction.vonMangoldt =
      lamLe V +
      (muLe U * (ArithmeticFunction.vonMangoldt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) -
        muLe U * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamLe V) +
      muGt U * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamGt V) := by
    set ζ : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    set L : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
    have h1 : muLe U * (L * ζ) - muLe U * ζ * lamLe V = muLe U * ζ * lamGt V := by
      rw [mul_comm L ζ, ← mul_assoc, ← mul_sub]
      have hsub : L - lamLe V = lamGt V := by
        dsimp only [L]; rw [← lamLe_add_lamGt V]; abel
      rw [hsub]
    rw [h1, ← mul_assoc (muGt U) ζ (lamGt V), add_assoc, ← add_mul, ← add_mul,
      muLe_add_muGt U, muReal_mul_zeta, one_mul, lamLe_add_lamGt V]
  simpa using congrArg (fun f : ArithmeticFunction ℝ => f m) hfun

theorem Delta_Lambda_vaughan_split (U V : ℕ) (E : ℕ → ℂ) (I : Finset ℕ) (q a : ℕ) :
    Delta_Lambda E I q a =
      Delta_gen (vaughanSmall V) E I q a +
      Delta_gen (vaughanTypeI U V) E I q a +
      Delta_gen (vaughanTypeII U V) E I q a := by
  unfold Delta_Lambda Delta_gen
  have hcongr : ∀ S : Finset ℕ,
      ∑ m ∈ S, (ArithmeticFunction.vonMangoldt m : ℂ) * E m =
        (∑ m ∈ S, vaughanSmall V m * E m) +
        (∑ m ∈ S, vaughanTypeI U V m * E m) +
        (∑ m ∈ S, vaughanTypeII U V m * E m) := by
    intro S
    have hpt : ∀ m ∈ S, (ArithmeticFunction.vonMangoldt m : ℂ) * E m =
        vaughanSmall V m * E m + vaughanTypeI U V m * E m + vaughanTypeII U V m * E m := by
      intro m _; rw [vaughan_identity_exact U V m]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hcongr, hcongr]; ring

theorem vaughan_small_delta_bound {V q a : ℕ} (hV : 1 ≤ V) (hq : 1 ≤ q)
    {I : Finset ℕ} {E : ℕ → ℂ} {M0 : ℝ} (hM0 : 0 ≤ M0) (hE : ∀ m ∈ I, ‖E m‖ ≤ M0) :
    ‖Delta_gen (vaughanSmall V) E I q a‖ ≤ 2 * M0 * ((V : ℝ) * Real.log V) := by
  unfold Delta_gen
  have hsum_bound : ∀ S : Finset ℕ, S ⊆ I →
      ‖∑ m ∈ S, vaughanSmall V m * E m‖ ≤ M0 * ((V : ℝ) * Real.log V) := by
    intro S hSI
    have hlogV_nn : 0 ≤ Real.log V := Real.log_nonneg (by exact_mod_cast hV)
    have hle1 : ‖∑ m ∈ S, vaughanSmall V m * E m‖ ≤ ∑ m ∈ S, ‖vaughanSmall V m * E m‖ :=
      norm_sum_le _ _
    have hle2 : ∑ m ∈ S, ‖vaughanSmall V m * E m‖ ≤
        ∑ m ∈ S.filter (fun m => 1 ≤ m ∧ m ≤ V), M0 * Real.log V := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun m => 1 ≤ m ∧ m ≤ V)]
      have hzero : ∑ m ∈ S.filter (fun m => ¬ (1 ≤ m ∧ m ≤ V)), ‖vaughanSmall V m * E m‖ = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hnot := (Finset.mem_filter.mp hm).2
        unfold vaughanSmall lamLe
        rcases eq_or_ne m 0 with rfl | hm0
        · simp
        · have hgt : ¬ (m ≤ V) := by omega
          simp [hgt]
      rw [hzero, add_zero]
      refine Finset.sum_le_sum fun m hm => ?_
      have hmS : m ∈ S := (Finset.mem_filter.mp hm).1
      have ⟨hm1, hmV⟩ := (Finset.mem_filter.mp hm).2
      rw [norm_mul]
      have hnormLam : ‖vaughanSmall V m‖ ≤ Real.log V := by
        unfold vaughanSmall lamLe
        simp only [ArithmeticFunction.coe_mk, hmV, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        calc ArithmeticFunction.vonMangoldt m ≤ Real.log m := ArithmeticFunction.vonMangoldt_le_log
          _ ≤ Real.log V := Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmV)
      calc ‖vaughanSmall V m‖ * ‖E m‖ ≤ Real.log V * M0 :=
            mul_le_mul hnormLam (hE m (hSI hmS)) (norm_nonneg _) hlogV_nn
        _ = M0 * Real.log V := mul_comm _ _
    have hcard : (S.filter (fun m => 1 ≤ m ∧ m ≤ V)).card ≤ V := by
      have hsub : S.filter (fun m => 1 ≤ m ∧ m ≤ V) ⊆ Finset.Icc 1 V := by
        intro m hm; exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hm).2
      calc (S.filter (fun m => 1 ≤ m ∧ m ≤ V)).card ≤ (Finset.Icc 1 V).card :=
            Finset.card_le_card hsub
        _ = V := by simp
    calc ‖∑ m ∈ S, vaughanSmall V m * E m‖
        ≤ ∑ m ∈ S.filter (fun m => 1 ≤ m ∧ m ≤ V), M0 * Real.log V := hle1.trans hle2
      _ = ((S.filter (fun m => 1 ≤ m ∧ m ≤ V)).card : ℝ) * (M0 * Real.log V) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (V : ℝ) * (M0 * Real.log V) := by gcongr
      _ = M0 * ((V : ℝ) * Real.log V) := by ring
  have h1 := hsum_bound (I.filter (fun m => m % q = a % q)) (Finset.filter_subset _ _)
  have h2 := hsum_bound (I.filter (fun m => Nat.Coprime m q)) (Finset.filter_subset _ _)
  have htot_ge1 : (1 : ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hinv_le1 : ‖((q.totient : ℂ))⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ htot_ge1
  calc ‖(∑ m ∈ I.filter (fun m => m % q = a % q), vaughanSmall V m * E m) -
          ((q.totient : ℂ))⁻¹ * ∑ m ∈ I.filter (fun m => Nat.Coprime m q), vaughanSmall V m * E m‖
      ≤ ‖∑ m ∈ I.filter (fun m => m % q = a % q), vaughanSmall V m * E m‖ +
        ‖((q.totient : ℂ))⁻¹ * ∑ m ∈ I.filter (fun m => Nat.Coprime m q), vaughanSmall V m * E m‖ :=
        norm_sub_le _ _
    _ = ‖∑ m ∈ I.filter (fun m => m % q = a % q), vaughanSmall V m * E m‖ +
        ‖((q.totient : ℂ))⁻¹‖ * ‖∑ m ∈ I.filter (fun m => Nat.Coprime m q), vaughanSmall V m * E m‖ := by
        rw [norm_mul]
    _ ≤ M0 * ((V : ℝ) * Real.log V) + 1 * (M0 * ((V : ℝ) * Real.log V)) := by gcongr
    _ = 2 * M0 * ((V : ℝ) * Real.log V) := by ring

/-- Paper 1 sampler constants. -/
def cH1 (D : ℕ) : ℕ := 20 * (D + 1)
def cK (D : ℕ) : ℕ := 100 * (D + 1) ^ 2
def cΓ (D : ℕ) : ℕ := 100000 * (D + 1) ^ 3
def cR0 (D : ℕ) : ℕ := 41 * D * (D + 1)

lemma sampler_constants (D : ℕ) (hD : 1 ≤ D) :
    (800 * cR0 D + 1) ≤ (cΓ D - cH1 D - 3) ∧
    810 * cR0 D + cK D + 2 ≤ cΓ D := by
  unfold cR0 cΓ cK cH1
  have h1 : 800 * (41 * D * (D + 1)) + 1 + 20 * (D + 1) + 3 ≤ 100000 * (D + 1) ^ 3 := by
    nlinarith [mul_pos (show 0 < D by omega) (show 0 < D by omega),
      mul_pos (mul_pos (show 0 < D by omega) (show 0 < D by omega)) (show 0 < D by omega)]
  have h2 : 810 * (41 * D * (D + 1)) + 100 * (D + 1) ^ 2 + 2 ≤ 100000 * (D + 1) ^ 3 := by
    nlinarith [mul_pos (show 0 < D by omega) (show 0 < D by omega),
      mul_pos (mul_pos (show 0 < D by omega) (show 0 < D by omega)) (show 0 < D by omega)]
  exact ⟨by omega, h2⟩

lemma cauchy_schwarz_dispersion {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (β : ι → ℂ) (α : ι → κ → ℂ) :
    ‖∑ i ∈ I, β i * (∑ j ∈ J, α i j)‖ ^ 2 ≤
      (∑ i ∈ I, ‖β i‖ ^ 2) * ∑ i ∈ I, ‖∑ j ∈ J, α i j‖ ^ 2 := by
  have h1 : ‖∑ i ∈ I, β i * (∑ j ∈ J, α i j)‖ ≤
      ∑ i ∈ I, ‖β i‖ * ‖∑ j ∈ J, α i j‖ := by
    calc ‖∑ i ∈ I, β i * (∑ j ∈ J, α i j)‖
        ≤ ∑ i ∈ I, ‖β i * (∑ j ∈ J, α i j)‖ := norm_sum_le _ _
      _ = ∑ i ∈ I, ‖β i‖ * ‖∑ j ∈ J, α i j‖ := by simp_rw [norm_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq I (fun i => ‖β i‖) (fun i => ‖∑ j ∈ J, α i j‖))

lemma sum_norm_sq_expand {ι κ : Type*} (I : Finset ι) (J : Finset κ) (α : ι → κ → ℂ) :
    ∑ i ∈ I, ‖∑ j ∈ J, α i j‖ ^ 2 =
      (∑ p ∈ J ×ˢ J, ∑ i ∈ I, α i p.1 * starRingEnd ℂ (α i p.2)).re := by
  have hpt : ∀ i ∈ I, (‖∑ j ∈ J, α i j‖ ^ 2 : ℝ) =
      (∑ j1 ∈ J, ∑ j2 ∈ J, α i j1 * starRingEnd ℂ (α i j2)).re := by
    intro i _
    have hmul : (∑ j ∈ J, α i j) * starRingEnd ℂ (∑ j ∈ J, α i j) =
        ((‖∑ j ∈ J, α i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre : ((∑ j ∈ J, α i j) * starRingEnd ℂ (∑ j ∈ J, α i j)).re = ‖∑ j ∈ J, α i j‖ ^ 2 := by
      rw [hmul, Complex.ofReal_re]
    rw [← hre, map_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j1 _ => ?_
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl hpt, ← Complex.re_sum]
  congr 1
  rw [Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j1 _ => ?_
  rw [Finset.sum_comm]

/-! ## Section 2: Repaired Frozen-Spec Definitions (Aligned with Duet A) -/

/-- Bad-tuple predicate matching Duet A's `DigitSums.H1.FullLevel.BadSet` (`FullLevelJoint.lean:66`). -/
def BadSet (D R H E β : ℝ) (g : ℕ) (x h0 : ℕ → ℕ → ℕ → ℝ) (S : Finset (ℕ × ℕ × ℕ × ℤ)) :
    Prop :=
  ∀ t ∈ S, t.1 ∈ dy D ∧ t.2.1 ∈ dy R ∧ t.2.2.1 ∈ dy R ∧
    h0 t.1 t.2.1 t.2.2.1 ≤ (t.2.2.2 : ℝ) ∧ (t.2.2.2 : ℝ) ≤ h0 t.1 t.2.1 t.2.2.1 + H ∧
    dnint (x t.1 t.2.1 t.2.2.1 +
      (t.2.2.2 : ℝ) * (t.1 : ℝ) ^ 2 * (g : ℝ) ^ 2 * t.2.1 * t.2.2.1 * β) ≤ E

/-- **REPAIRED Frozen Spec of `fd-lem:joint` (aligned verbatim with Duet A's proved
`DigitSums.H1.joint_recurrence`, `FullLevelJoint.lean:77-88`):**
Restores existential `T0`, `1 ≤ g ≤ T`, `T^200 ≤ H`, `0 < E`, `T^200 ≤ E⁻¹`, `1 ≤ D, R`,
dyadic `BadSet` with `h : ℤ`, and exact constants `c_joint = C_joint = 1`. -/
def Lem_JointRecurrence_DuetA : Prop :=
  ∃ T0 : ℝ, ∀ T : ℝ, T0 ≤ T → ∀ g : ℕ, 1 ≤ g → (g : ℝ) ≤ T →
    ∀ (H E D R β : ℝ), T ^ 200 ≤ H → 0 < E → T ^ 200 ≤ E⁻¹ → 1 ≤ D → 1 ≤ R →
    ∀ (x h0 : ℕ → ℕ → ℕ → ℝ) (S : Finset (ℕ × ℕ × ℕ × ℤ)),
      BadSet D R H E β g x h0 S →
      D * R ^ 2 * H / T ≤ (S.card : ℝ) →
      ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ T ^ 160 ∧
        dnint ((k : ℝ) * β) ≤ T ^ 160 * E / (H * D ^ 2 * R ^ 2)

/-- **REPAIRED Frozen Spec of `fd-lem:sampler-column` (1-slope, aligned with Duet A's
`ColumnCS.row_bound`):**
Restores:
1. `q`-dependent exceptional slope set `E_exc q ⊆ Aset` (since progression step `q` gives
   effective slope `a q`),
2. explicit mass factor `M_E` on the main sampler bound,
3. explicit additive short-piece error `C_short * L_p * M0` (Duet A's `2^{3l} L_p M0`). -/
def Lem_SamplerColumn_1Slope_Repaired
    (Qset Aset : Finset ℕ) (P : ℕ → ℕ → Finset ℕ) (E : ℕ → ℂ)
    (n : ℕ) (A L u M_E M0 C_col C_exc C_short L_p c c1 : ℝ) : Prop :=
  ∀ q ∈ Qset, ∃ E_exc : Finset ℕ,
    E_exc ⊆ Aset ∧
    (E_exc.card : ℝ) ≤ C_exc * (2 : ℝ) ^ (-c * (n : ℝ)) * A ∧
    ∀ a ∈ Aset, a ∉ E_exc →
      ‖∑ v ∈ P q a, E (a * v)‖ ≤
        L * M_E * ((n : ℝ) ^ C_col * u + C_col * (2 : ℝ) ^ (-c1 * (n : ℝ))) +
          C_short * L_p * M0

/-- **REPAIRED Frozen Spec of `fd-lem:sampler-column` (2-slope, aligned with Duet A's
`ColumnFinalTypeII.pair_good`):**
Restores the mass factor `M_E ^ 2` on the main sampler bound and additive short-piece error
`C_short * L_p * M0 ^ 2`. -/
def Lem_SamplerColumn_2Slope_Repaired {ι κ : Type*} [DecidableEq κ]
    (I_col : Finset ι) (J_row : Finset κ) (α : ι → κ → ℂ)
    (n : ℕ) (A_tot L_col α_max M_E M0 u C_col C_exc C_short L_p c c1 : ℝ) : Prop :=
  ∃ E_exc : Finset (κ × κ),
    E_exc ⊆ J_row ×ˢ J_row ∧
    (E_exc.card : ℝ) ≤ C_exc * (2 : ℝ) ^ (-c * (n : ℝ)) * A_tot ^ 2 ∧
    ∀ j1 ∈ J_row, ∀ j2 ∈ J_row, j1 ≠ j2 → (j1, j2) ∉ E_exc →
      ‖∑ i ∈ I_col, α i j1 * starRingEnd ℂ (α i j2)‖ ≤
        α_max ^ 2 * (L_col * M_E ^ 2 * ((n : ℝ) ^ C_col * u + C_col * (2 : ℝ) ^ (-c1 * (n : ℝ))) +
          C_short * L_p * M0 ^ 2)

/-! ## Section 3: Repaired Theorems at Full Paper 1 Strength -/

/-- **REPAIRED Step 3 Bad-Tuple Elimination (`prop:high-full` Step 3) from `Lem_JointRecurrence_DuetA`:**
Directly matches Duet A's `highFull_step3_bad_lt` (`FullLevelJoint.lean:122`), closing the
`Lem_JointRecurrence` mismatch at FULL Paper 1 strength. -/
theorem high_bad_tuple_count_bound_repaired (hJoint : Lem_JointRecurrence_DuetA) :
    ∃ Tstar : ℝ, ∀ (Dd Ws Wm g : ℕ) (Bg N γ' H E D R c0 : ℝ),
      1 ≤ Dd → 2 ≤ Bg → 1 ≤ Wm → 0 < N →
      Tstar ≤ Bg ^ (5 * cR0 Dd * Ws) → 1 ≤ g → (g : ℝ) ≤ Bg ^ (5 * cR0 Dd * Ws) →
      (Bg ^ (5 * cR0 Dd * Ws)) ^ 200 ≤ H → 0 < E → (Bg ^ (5 * cR0 Dd * Ws)) ^ 200 ≤ E⁻¹ →
      1 ≤ D → 1 ≤ R →
      Bg ^ (cΓ Dd * Ws) ≤ N * |γ'| →
      |γ'| * Bg ^ ((cΓ Dd - cH1 Dd - 3) * Ws) ≤ 1 →
      E * N ≤ c0 * Bg ^ (cK Dd * Ws) * (g : ℝ) ^ 2 * (H * D ^ 2 * R ^ 2) →
      c0 ≤ Bg ^ Ws → 2 * (Wm : ℝ) ≤ Bg ^ Ws →
      ∀ (x h0 : ℕ → ℕ → ℕ → ℝ) (S : Finset (ℕ × ℕ × ℕ × ℤ)),
        BadSet D R H E ((Wm : ℝ) * γ') g x h0 S →
        (S.card : ℝ) < D * R ^ 2 * H / Bg ^ (5 * cR0 Dd * Ws) := by
  obtain ⟨T0, hT0⟩ := hJoint
  refine ⟨max T0 1, ?_⟩
  intro Dd Ws Wm g Bg N γ' H E D R c0 hDd hB hWm hN hT hg hgT hH hE hEi hD hR hlow hup hEN
    hc0 hW2 x h0 S hS
  set T := Bg ^ (5 * cR0 Dd * Ws) with hTdef
  have hB1 : (1 : ℝ) ≤ Bg := by linarith
  have hB0 : (0 : ℝ) < Bg := by linarith
  have hHpos : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hDR : 0 < H * D ^ 2 * R ^ 2 := by positivity
  have hWs1 : 1 ≤ Ws := by
    rcases Nat.eq_zero_or_pos Ws with h | h
    · subst h; simp at hW2
      have : (1 : ℝ) ≤ Wm := by exact_mod_cast hWm
      linarith
    · exact h
  obtain ⟨hc1, hc2⟩ := sampler_constants Dd hDd
  have hT160 : T ^ 160 = Bg ^ (800 * cR0 Dd * Ws) := by
    rw [hTdef, ← pow_mul]; congr 1; ring
  by_contra hc
  push Not at hc
  obtain ⟨k, hk1, hkT, hk⟩ := hT0 T (le_trans (le_max_left _ _) hT) g hg hgT H E D R
    ((Wm : ℝ) * γ') hH hE hEi hD hR x h0 S hS hc
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hWpos : (0 : ℝ) < Wm := by exact_mod_cast hWm
  have hγup : |γ'| * Bg ^ (800 * cR0 Dd * Ws) * Bg ^ Ws ≤ 1 := by
    have hpow : Bg ^ (800 * cR0 Dd * Ws) * Bg ^ Ws ≤ Bg ^ ((cΓ Dd - cH1 Dd - 3) * Ws) := by
      rw [← pow_add]
      apply pow_le_pow_right₀ hB1
      calc 800 * cR0 Dd * Ws + Ws = (800 * cR0 Dd + 1) * Ws := by ring
        _ ≤ (cΓ Dd - cH1 Dd - 3) * Ws := Nat.mul_le_mul_right Ws hc1
    calc |γ'| * Bg ^ (800 * cR0 Dd * Ws) * Bg ^ Ws
        = |γ'| * (Bg ^ (800 * cR0 Dd * Ws) * Bg ^ Ws) := by ring
      _ ≤ |γ'| * Bg ^ ((cΓ Dd - cH1 Dd - 3) * Ws) :=
          mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ ≤ 1 := hup
  have hhalf : |(k : ℝ) * ((Wm : ℝ) * γ')| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hkpos, abs_of_pos hWpos]
    have hk' : (k : ℝ) ≤ Bg ^ (800 * cR0 Dd * Ws) := by rw [← hT160]; exact hkT
    have h1 : (k : ℝ) * |γ'| ≤ Bg ^ (800 * cR0 Dd * Ws) * |γ'| :=
      mul_le_mul_of_nonneg_right hk' (abs_nonneg _)
    have h3 : (k : ℝ) * |γ'| * (2 * Wm) ≤ 1 := by
      calc (k : ℝ) * |γ'| * (2 * Wm) ≤ Bg ^ (800 * cR0 Dd * Ws) * |γ'| * Bg ^ Ws :=
            mul_le_mul h1 hW2 (by positivity) (by positivity)
        _ ≤ 1 := by linarith
    nlinarith
  have hdn := abs_le_dnint_of_abs_le_half hhalf
  have hlowk : Bg ^ (cΓ Dd * Ws) / N ≤ dnint ((k : ℝ) * ((Wm : ℝ) * γ')) := by
    refine le_trans ?_ hdn
    rw [abs_mul, abs_mul, abs_of_pos hkpos, abs_of_pos hWpos, div_le_iff₀ hN]
    have hkW : (1 : ℝ) ≤ (k : ℝ) * Wm := by
      have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have h2 : (1 : ℝ) ≤ (Wm : ℝ) := by exact_mod_cast hWm
      nlinarith
    calc Bg ^ (cΓ Dd * Ws) ≤ N * |γ'| := hlow
      _ = 1 * (N * |γ'|) := by ring
      _ ≤ ((k : ℝ) * Wm) * (N * |γ'|) := mul_le_mul_of_nonneg_right hkW (by positivity)
      _ = (k : ℝ) * ((Wm : ℝ) * |γ'|) * N := by ring
  have hthr : T ^ 160 * E / (H * D ^ 2 * R ^ 2) < Bg ^ (cΓ Dd * Ws) / N := by
    rw [div_lt_div_iff₀ hDR hN]
    have hg2 : (g : ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg g) hgT 2
    have hT2 : T ^ 2 = Bg ^ (10 * cR0 Dd * Ws) := by
      rw [hTdef, ← pow_mul]; congr 1; ring
    have hexp : 800 * cR0 Dd * Ws + 10 * cR0 Dd * Ws + cK Dd * Ws + Ws < cΓ Dd * Ws := by
      have hmul := Nat.mul_le_mul_right Ws hc2
      calc 800 * cR0 Dd * Ws + 10 * cR0 Dd * Ws + cK Dd * Ws + Ws
          = (810 * cR0 Dd + cK Dd + 1) * Ws := by ring
        _ < (810 * cR0 Dd + cK Dd + 2) * Ws := Nat.mul_lt_mul_of_pos_right (by omega) hWs1
        _ ≤ cΓ Dd * Ws := hmul
    have hpow : Bg ^ (800 * cR0 Dd * Ws) * Bg ^ (10 * cR0 Dd * Ws) * Bg ^ (cK Dd * Ws) *
        Bg ^ Ws < Bg ^ (cΓ Dd * Ws) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      exact pow_lt_pow_right₀ (by linarith) hexp
    calc T ^ 160 * E * N = T ^ 160 * (E * N) := by ring
      _ ≤ T ^ 160 * (c0 * Bg ^ (cK Dd * Ws) * (g : ℝ) ^ 2 * (H * D ^ 2 * R ^ 2)) :=
          mul_le_mul_of_nonneg_left hEN (by positivity)
      _ ≤ T ^ 160 * (Bg ^ Ws * Bg ^ (cK Dd * Ws) * T ^ 2 * (H * D ^ 2 * R ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hDR.le
          apply mul_le_mul _ hg2 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hc0 (by positivity)
      _ = (Bg ^ (800 * cR0 Dd * Ws) * Bg ^ (10 * cR0 Dd * Ws) * Bg ^ (cK Dd * Ws) * Bg ^ Ws) *
            (H * D ^ 2 * R ^ 2) := by rw [hT160, hT2]; ring
      _ < Bg ^ (cΓ Dd * Ws) * (H * D ^ 2 * R ^ 2) := mul_lt_mul_of_pos_right hpow hDR
  linarith

/-- **REPAIRED Type I Dyadic Box Bound from `Lem_SamplerColumn_1Slope_Repaired`:**
Allows `E_exc` to depend on `q`, tracks mass factor `M_E`, and propagates the additive
short-piece error `C_short * L_p * M0`. -/
theorem high_typeI_box_from_sampler_column_repaired
    {Qset Aset : Finset ℕ} {P : ℕ → ℕ → Finset ℕ} {lam α E : ℕ → ℂ}
    {C0 n : ℕ} {Q0 A L α_max M_E M0 u C_col C_exc C_short L_p c c1 : ℝ}
    (hQ0 : 1 ≤ Q0) (hwf : IsWellFactorable lam Q0 C0)
    (hAcard : (Aset.card : ℝ) ≤ A) (hL : 0 ≤ L)
    (hPcard : ∀ q ∈ Qset, ∀ a ∈ Aset, ((P q a).card : ℝ) ≤ L)
    (hα_nn : 0 ≤ α_max) (hα : ∀ a ∈ Aset, ‖α a‖ ≤ α_max)
    (hM_E : 0 ≤ M_E) (hM0 : 0 ≤ M0) (hShort_nn : 0 ≤ C_short * L_p * M0)
    (hE : ∀ q ∈ Qset, ∀ a ∈ Aset, ∀ v ∈ P q a, ‖E (a * v)‖ ≤ M0)
    (hcol_nn : 0 ≤ (n : ℝ) ^ C_col * u + C_col * (2 : ℝ) ^ (-c1 * (n : ℝ)))
    (hCol1 : Lem_SamplerColumn_1Slope_Repaired Qset Aset P E n A L u M_E M0 C_col C_exc C_short L_p c c1) :
    ‖∑ q ∈ Qset, lam q * ∑ a ∈ Aset, α a * ∑ v ∈ P q a, E (a * v)‖ ≤
      (∑ q ∈ Qset, (tau (2 * C0) q : ℝ)) * α_max * A *
        (L * M_E * ((n : ℝ) ^ C_col * u + C_col * (2 : ℝ) ^ (-c1 * (n : ℝ))) +
          C_short * L_p * M0 +
          L * M0 * (C_exc * (2 : ℝ) ^ (-c * (n : ℝ)))) := by
  set B_col : ℝ := (n : ℝ) ^ C_col * u + C_col * (2 : ℝ) ^ (-c1 * (n : ℝ))
  have hinner : ∀ q ∈ Qset,
      ‖∑ a ∈ Aset, α a * ∑ v ∈ P q a, E (a * v)‖ ≤
        α_max * A * (L * M_E * B_col + C_short * L_p * M0 + L * M0 * (C_exc * (2 : ℝ) ^ (-c * (n : ℝ)))) := by
    intro q hq
    obtain ⟨E_exc, _, hE_card, hGood⟩ := hCol1 q hq
    rw [← Finset.sum_filter_add_sum_filter_not Aset (fun a => a ∈ E_exc)]
    have htri := norm_add_le
      (∑ a ∈ Aset.filter (fun a => a ∈ E_exc), α a * ∑ v ∈ P q a, E (a * v))
      (∑ a ∈ Aset.filter (fun a => a ∉ E_exc), α a * ∑ v ∈ P q a, E (a * v))
    have hbad : ‖∑ a ∈ Aset.filter (fun a => a ∈ E_exc), α a * ∑ v ∈ P q a, E (a * v)‖ ≤
        α_max * A * (L * M0 * (C_exc * (2 : ℝ) ^ (-c * (n : ℝ)))) := by
      calc ‖∑ a ∈ Aset.filter (fun a => a ∈ E_exc), α a * ∑ v ∈ P q a, E (a * v)‖
          ≤ ∑ a ∈ Aset.filter (fun a => a ∈ E_exc), ‖α a * ∑ v ∈ P q a, E (a * v)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _a ∈ Aset.filter (fun a => a ∈ E_exc), α_max * (L * M0) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have haA : a ∈ Aset := (Finset.mem_filter.mp ha).1
            rw [norm_mul]
            have hEv : ‖∑ v ∈ P q a, E (a * v)‖ ≤ L * M0 := by
              calc ‖∑ v ∈ P q a, E (a * v)‖
                  ≤ ∑ v ∈ P q a, ‖E (a * v)‖ := norm_sum_le _ _
                _ ≤ ∑ _v ∈ P q a, M0 := Finset.sum_le_sum fun v hv => hE q hq a haA v hv
                _ = ((P q a).card : ℝ) * M0 := by rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ L * M0 := mul_le_mul_of_nonneg_right (hPcard q hq a haA) hM0
            exact mul_le_mul (hα a haA) hEv (norm_nonneg _) hα_nn
        _ = ((Aset.filter (fun a => a ∈ E_exc)).card : ℝ) * (α_max * (L * M0)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (E_exc.card : ℝ) * (α_max * (L * M0)) := by
            have hsub2 : Aset.filter (fun a => a ∈ E_exc) ⊆ E_exc := fun a ha =>
              (Finset.mem_filter.mp ha).2
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub2) (by positivity)
        _ ≤ (C_exc * (2 : ℝ) ^ (-c * (n : ℝ)) * A) * (α_max * (L * M0)) :=
            mul_le_mul_of_nonneg_right hE_card (by positivity)
        _ = α_max * A * (L * M0 * (C_exc * (2 : ℝ) ^ (-c * (n : ℝ)))) := by ring
    have hgood : ‖∑ a ∈ Aset.filter (fun a => a ∉ E_exc), α a * ∑ v ∈ P q a, E (a * v)‖ ≤
        α_max * A * (L * M_E * B_col + C_short * L_p * M0) := by
      calc ‖∑ a ∈ Aset.filter (fun a => a ∉ E_exc), α a * ∑ v ∈ P q a, E (a * v)‖
          ≤ ∑ a ∈ Aset.filter (fun a => a ∉ E_exc), ‖α a * ∑ v ∈ P q a, E (a * v)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _a ∈ Aset.filter (fun a => a ∉ E_exc),
              α_max * (L * M_E * B_col + C_short * L_p * M0) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have haA : a ∈ Aset := (Finset.mem_filter.mp ha).1
            have haNot : a ∉ E_exc := (Finset.mem_filter.mp ha).2
            rw [norm_mul]
            exact mul_le_mul (hα a haA) (hGood a haA haNot) (norm_nonneg _) hα_nn
        _ = ((Aset.filter (fun a => a ∉ E_exc)).card : ℝ) *
              (α_max * (L * M_E * B_col + C_short * L_p * M0)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Aset.card : ℝ) * (α_max * (L * M_E * B_col + C_short * L_p * M0)) := by
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
        _ ≤ A * (α_max * (L * M_E * B_col + C_short * L_p * M0)) :=
            mul_le_mul_of_nonneg_right hAcard (by positivity)
        _ = α_max * A * (L * M_E * B_col + C_short * L_p * M0) := by ring
    linarith
  calc ‖∑ q ∈ Qset, lam q * ∑ a ∈ Aset, α a * ∑ v ∈ P q a, E (a * v)‖
      ≤ ∑ q ∈ Qset, ‖lam q * ∑ a ∈ Aset, α a * ∑ v ∈ P q a, E (a * v)‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Qset, (tau (2 * C0) q : ℝ) *
          (α_max * A * (L * M_E * B_col + C_short * L_p * M0 + L * M0 * (C_exc * (2 : ℝ) ^ (-c * (n : ℝ))))) := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [norm_mul]
        exact mul_le_mul (well_factorable_norm_le_tau hQ0 hwf q) (hinner q hq)
          (norm_nonneg _) (Nat.cast_nonneg _)
    _ = (∑ q ∈ Qset, (tau (2 * C0) q : ℝ)) * α_max * A *
          (L * M_E * B_col + C_short * L_p * M0 + L * M0 * (C_exc * (2 : ℝ) ^ (-c * (n : ℝ)))) := by
        rw [← Finset.sum_mul]; ring

/-- **REPAIRED Type II Dispersion Bound from `Lem_SamplerColumn_2Slope_Repaired`:**
Tracks `M_E ^ 2` and additive short-piece error `C_short * L_p * M0 ^ 2`. -/
theorem high_typeII_dispersion_from_sampler_column_repaired {ι κ : Type*} [DecidableEq κ]
    {I_col : Finset ι} {J_row : Finset κ} {β : ι → ℂ} {α : ι → κ → ℂ}
    {n : ℕ} {A_tot L_col α_max M_E M0 u C_col C_exc C_short L_p c c1 : ℝ}
    (hJcard : (J_row.card : ℝ) ≤ A_tot)
    (hα_nn : 0 ≤ α_max) (_hM_E : 0 ≤ M_E) (hM0 : 0 ≤ M0) (hL_nn : 0 ≤ L_col)
    (hShort_nn : 0 ≤ C_short * L_p * M0 ^ 2)
    (hα_bd : ∀ i ∈ I_col, ∀ j ∈ J_row, ‖α i j‖ ≤ α_max * M0)
    (hcol_nn : 0 ≤ (n : ℝ) ^ C_col * u + C_col * (2 : ℝ) ^ (-c1 * (n : ℝ)))
    (hCol2 : Lem_SamplerColumn_2Slope_Repaired I_col J_row α n A_tot L_col α_max M_E M0 u C_col C_exc C_short L_p c c1) :
    ‖∑ i ∈ I_col, β i * (∑ j ∈ J_row, α i j)‖ ≤
      Real.sqrt ((∑ i ∈ I_col, ‖β i‖ ^ 2) *
        (A_tot * (I_col.card : ℝ) * (α_max * M0) ^ 2 +
          C_exc * (2 : ℝ) ^ (-c * (n : ℝ)) * A_tot ^ 2 * (I_col.card : ℝ) * (α_max * M0) ^ 2 +
          A_tot ^ 2 * α_max ^ 2 *
            (L_col * M_E ^ 2 * ((n : ℝ) ^ C_col * u + C_col * (2 : ℝ) ^ (-c1 * (n : ℝ))) +
              C_short * L_p * M0 ^ 2))) := by
  obtain ⟨E_exc, _, hE_card, hGood2⟩ := hCol2
  set B_col : ℝ := (n : ℝ) ^ C_col * u + C_col * (2 : ℝ) ^ (-c1 * (n : ℝ))
  set B_pair : ℝ := L_col * M_E ^ 2 * B_col + C_short * L_p * M0 ^ 2
  set S_inner : ℝ :=
    A_tot * (I_col.card : ℝ) * (α_max * M0) ^ 2 +
    C_exc * (2 : ℝ) ^ (-c * (n : ℝ)) * A_tot ^ 2 * (I_col.card : ℝ) * (α_max * M0) ^ 2 +
    A_tot ^ 2 * α_max ^ 2 * B_pair
  have hcs := cauchy_schwarz_dispersion I_col J_row β α
  have hexpand : ∑ i ∈ I_col, ‖∑ j ∈ J_row, α i j‖ ^ 2 ≤ S_inner := by
    rw [sum_norm_sq_expand]
    have hre_le : (∑ p ∈ J_row ×ˢ J_row, ∑ i ∈ I_col, α i p.1 * starRingEnd ℂ (α i p.2)).re ≤
        ∑ p ∈ J_row ×ˢ J_row, ‖∑ i ∈ I_col, α i p.1 * starRingEnd ℂ (α i p.2)‖ :=
      (Complex.re_le_norm _).trans (norm_sum_le _ _)
    have hsplit_norm : ∑ p ∈ J_row ×ˢ J_row, ‖∑ i ∈ I_col, α i p.1 * starRingEnd ℂ (α i p.2)‖ =
        (∑ p ∈ (J_row ×ˢ J_row).filter (fun p : κ × κ => p.1 = p.2),
          ‖∑ i ∈ I_col, α i p.1 * starRingEnd ℂ (α i p.2)‖) +
        (∑ p ∈ ((J_row ×ˢ J_row).filter (fun p : κ × κ => p.1 ≠ p.2)).filter (fun p => p ∈ E_exc),
          ‖∑ i ∈ I_col, α i p.1 * starRingEnd ℂ (α i p.2)‖) +
        (∑ p ∈ ((J_row ×ˢ J_row).filter (fun p : κ × κ => p.1 ≠ p.2)).filter (fun p => p ∉ E_exc),
          ‖∑ i ∈ I_col, α i p.1 * starRingEnd ℂ (α i p.2)‖) := by
      rw [← Finset.sum_filter_add_sum_filter_not (J_row ×ˢ J_row) (fun p : κ × κ => p.1 = p.2),
        ← Finset.sum_filter_add_sum_filter_not
          ((J_row ×ˢ J_row).filter (fun p : κ × κ => p.1 ≠ p.2)) (fun p : κ × κ => p ∈ E_exc),
        add_assoc]
    have htriv : ∀ p ∈ J_row ×ˢ J_row,
        ‖∑ i ∈ I_col, α i p.1 * starRingEnd ℂ (α i p.2)‖ ≤ (I_col.card : ℝ) * (α_max * M0) ^ 2 := by
      intro p hp
      have hp1 : p.1 ∈ J_row := (Finset.mem_product.mp hp).1
      have hp2 : p.2 ∈ J_row := (Finset.mem_product.mp hp).2
      calc ‖∑ i ∈ I_col, α i p.1 * starRingEnd ℂ (α i p.2)‖
          ≤ ∑ i ∈ I_col, ‖α i p.1 * starRingEnd ℂ (α i p.2)‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ I_col, (α_max * M0) ^ 2 := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [norm_mul, Complex.norm_conj, sq]
            exact mul_le_mul (hα_bd i hi p.1 hp1) (hα_bd i hi p.2 hp2)
              (norm_nonneg _) (by positivity)
        _ = (I_col.card : ℝ) * (α_max * M0) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hdiag : ∑ p ∈ (J_row ×ˢ J_row).filter (fun p : κ × κ => p.1 = p.2),
        ‖∑ i ∈ I_col, α i p.1 * starRingEnd ℂ (α i p.2)‖ ≤
        A_tot * (I_col.card : ℝ) * (α_max * M0) ^ 2 := by
      have hcard_diag : ((J_row ×ˢ J_row).filter (fun p : κ × κ => p.1 = p.2)).card ≤ J_row.card := by
        have hsub : (J_row ×ˢ J_row).filter (fun p : κ × κ => p.1 = p.2) ⊆
            J_row.image (fun j => (j, j)) := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
          exact ⟨p.1, hp.1.1, Prod.ext rfl hp.2⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      calc ∑ p ∈ (J_row ×ˢ J_row).filter (fun p : κ × κ => p.1 = p.2),
              ‖∑ i ∈ I_col, α i p.1 * starRingEnd ℂ (α i p.2)‖
          ≤ ∑ _p ∈ (J_row ×ˢ J_row).filter (fun p : κ × κ => p.1 = p.2),
              (I_col.card : ℝ) * (α_max * M0) ^ 2 :=
            Finset.sum_le_sum fun p hp => htriv p (Finset.mem_filter.mp hp).1
        _ = (((J_row ×ˢ J_row).filter (fun p : κ × κ => p.1 = p.2)).card : ℝ) *
              ((I_col.card : ℝ) * (α_max * M0) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ A_tot * ((I_col.card : ℝ) * (α_max * M0) ^ 2) :=
            mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast hcard_diag) hJcard) (by positivity)
        _ = A_tot * (I_col.card : ℝ) * (α_max * M0) ^ 2 := by ring
    have hexcept : ∑ p ∈ ((J_row ×ˢ J_row).filter (fun p : κ × κ => p.1 ≠ p.2)).filter (fun p => p ∈ E_exc),
        ‖∑ i ∈ I_col, α i p.1 * starRingEnd ℂ (α i p.2)‖ ≤
        C_exc * (2 : ℝ) ^ (-c * (n : ℝ)) * A_tot ^ 2 * (I_col.card : ℝ) * (α_max * M0) ^ 2 := by
      have hsub : ((J_row ×ˢ J_row).filter (fun p : κ × κ => p.1 ≠ p.2)).filter (fun p => p ∈ E_exc) ⊆ E_exc :=
        fun p hp => (Finset.mem_filter.mp hp).2
      calc ∑ p ∈ ((J_row ×ˢ J_row).filter (fun p : κ × κ => p.1 ≠ p.2)).filter (fun p => p ∈ E_exc),
              ‖∑ i ∈ I_col, α i p.1 * starRingEnd ℂ (α i p.2)‖
          ≤ ∑ _p ∈ ((J_row ×ˢ J_row).filter (fun p : κ × κ => p.1 ≠ p.2)).filter (fun p => p ∈ E_exc),
              (I_col.card : ℝ) * (α_max * M0) ^ 2 :=
            Finset.sum_le_sum fun p hp => htriv p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        _ = ((((J_row ×ˢ J_row).filter (fun p : κ × κ => p.1 ≠ p.2)).filter (fun p => p ∈ E_exc)).card : ℝ) *
              ((I_col.card : ℝ) * (α_max * M0) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (E_exc.card : ℝ) * ((I_col.card : ℝ) * (α_max * M0) ^ 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
        _ ≤ (C_exc * (2 : ℝ) ^ (-c * (n : ℝ)) * A_tot ^ 2) * ((I_col.card : ℝ) * (α_max * M0) ^ 2) :=
            mul_le_mul_of_nonneg_right hE_card (by positivity)
        _ = C_exc * (2 : ℝ) ^ (-c * (n : ℝ)) * A_tot ^ 2 * (I_col.card : ℝ) * (α_max * M0) ^ 2 := by ring
    have hgood : ∑ p ∈ ((J_row ×ˢ J_row).filter (fun p : κ × κ => p.1 ≠ p.2)).filter (fun p => p ∉ E_exc),
        ‖∑ i ∈ I_col, α i p.1 * starRingEnd ℂ (α i p.2)‖ ≤
        A_tot ^ 2 * α_max ^ 2 * B_pair := by
      have hcard_le : ((((J_row ×ˢ J_row).filter (fun p : κ × κ => p.1 ≠ p.2)).filter (fun p => p ∉ E_exc)).card : ℝ) ≤
          A_tot ^ 2 := by
        have h1 : (((J_row ×ˢ J_row).filter (fun p : κ × κ => p.1 ≠ p.2)).filter (fun p => p ∉ E_exc)).card ≤
            (J_row ×ˢ J_row).card :=
          Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        rw [Finset.card_product] at h1
        calc ((((J_row ×ˢ J_row).filter (fun p : κ × κ => p.1 ≠ p.2)).filter (fun p => p ∉ E_exc)).card : ℝ)
            ≤ (J_row.card : ℝ) * (J_row.card : ℝ) := by exact_mod_cast h1
          _ = (J_row.card : ℝ) ^ 2 := (sq _).symm
          _ ≤ A_tot ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJcard 2
      calc ∑ p ∈ ((J_row ×ˢ J_row).filter (fun p : κ × κ => p.1 ≠ p.2)).filter (fun p => p ∉ E_exc),
              ‖∑ i ∈ I_col, α i p.1 * starRingEnd ℂ (α i p.2)‖
          ≤ ∑ _p ∈ ((J_row ×ˢ J_row).filter (fun p : κ × κ => p.1 ≠ p.2)).filter (fun p => p ∉ E_exc),
              α_max ^ 2 * B_pair := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_not := (Finset.mem_filter.mp hp).2
            have hp_inner := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
            have hp_prod := Finset.mem_product.mp hp_inner.1
            exact hGood2 p.1 hp_prod.1 p.2 hp_prod.2 hp_inner.2 hp_not
        _ = ((((J_row ×ˢ J_row).filter (fun p : κ × κ => p.1 ≠ p.2)).filter (fun p => p ∉ E_exc)).card : ℝ) *
              (α_max ^ 2 * B_pair) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ A_tot ^ 2 * (α_max ^ 2 * B_pair) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = A_tot ^ 2 * α_max ^ 2 * B_pair := by ring
    linarith
  have hsq : ‖∑ i ∈ I_col, β i * (∑ j ∈ J_row, α i j)‖ ^ 2 ≤
      (∑ i ∈ I_col, ‖β i‖ ^ 2) * S_inner :=
    hcs.trans (mul_le_mul_of_nonneg_left hexpand (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- **REPAIRED Top-Level Vaughan Assembly (`prop:high-full`):**
Combines unconditional Vaughan's identity (`Delta_Lambda_vaughan_split`, `vaughan_small_delta_bound`),
`well_factorable_norm_le_tau`, and the repaired 1-slope and 2-slope column bounds. -/
theorem prop_high_full_vaughan_assembly_repaired {ι κ : Type*} [DecidableEq κ]
    {U V C0 n : ℕ} {Q0 M_E M0 A L α_max u C_col C_exc C_short L_p c c1 A_tot L_col α2_max : ℝ}
    (hV : 1 ≤ V) (hQ0 : 1 ≤ Q0) (hM_E : 0 ≤ M_E) (hM0 : 0 ≤ M0)
    (hShort1_nn : 0 ≤ C_short * L_p * M0) (hShort2_nn : 0 ≤ C_short * L_p * M0 ^ 2)
    {lam : ℕ → ℂ} (hwf : IsWellFactorable lam Q0 C0)
    {Qset I Aset : Finset ℕ} (hQset : ∀ q ∈ Qset, 1 ≤ q)
    {E : ℕ → ℂ} (hE : ∀ m ∈ I, ‖E m‖ ≤ M0) (a_q : ℕ → ℕ)
    {P : ℕ → ℕ → Finset ℕ} {α1 : ℕ → ℂ}
    (hTypeI_eq : ∑ q ∈ Qset, lam q * Delta_gen (vaughanTypeI U V) E I q (a_q q) =
      ∑ q ∈ Qset, lam q * ∑ a ∈ Aset, α1 a * ∑ v ∈ P q a, E (a * v))
    (hAcard : (Aset.card : ℝ) ≤ A) (hL : 0 ≤ L)
    (hPcard : ∀ q ∈ Qset, ∀ a ∈ Aset, ((P q a).card : ℝ) ≤ L)
    (hα1_nn : 0 ≤ α_max) (hα1 : ∀ a ∈ Aset, ‖α1 a‖ ≤ α_max)
    (hE_box : ∀ q ∈ Qset, ∀ a ∈ Aset, ∀ v ∈ P q a, ‖E (a * v)‖ ≤ M0)
    (hcol_nn : 0 ≤ (n : ℝ) ^ C_col * u + C_col * (2 : ℝ) ^ (-c1 * (n : ℝ)))
    (hCol1 : Lem_SamplerColumn_1Slope_Repaired Qset Aset P E n A L u M_E M0 C_col C_exc C_short L_p c c1)
    {I_col : Finset ι} {J_row : Finset κ} {β : ι → ℂ} {α2 : ι → κ → ℂ}
    (hTypeII_eq : ∑ q ∈ Qset, lam q * Delta_gen (vaughanTypeII U V) E I q (a_q q) =
      ∑ i ∈ I_col, β i * ∑ j ∈ J_row, α2 i j)
    (hJcard : (J_row.card : ℝ) ≤ A_tot) (hα2_nn : 0 ≤ α2_max) (hL2_nn : 0 ≤ L_col)
    (hα2_bd : ∀ i ∈ I_col, ∀ j ∈ J_row, ‖α2 i j‖ ≤ α2_max * M0)
    (hCol2 : Lem_SamplerColumn_2Slope_Repaired I_col J_row α2 n A_tot L_col α2_max M_E M0 u C_col C_exc C_short L_p c c1) :
    ‖∑ q ∈ Qset, lam q * Delta_Lambda E I q (a_q q)‖ ≤
      2 * M0 * ((V : ℝ) * Real.log V) * (∑ q ∈ Qset, (tau (2 * C0) q : ℝ)) +
      (∑ q ∈ Qset, (tau (2 * C0) q : ℝ)) * α_max * A *
        (L * M_E * ((n : ℝ) ^ C_col * u + C_col * (2 : ℝ) ^ (-c1 * (n : ℝ))) +
          C_short * L_p * M0 + L * M0 * (C_exc * (2 : ℝ) ^ (-c * (n : ℝ)))) +
      Real.sqrt ((∑ i ∈ I_col, ‖β i‖ ^ 2) *
        (A_tot * (I_col.card : ℝ) * (α2_max * M0) ^ 2 +
          C_exc * (2 : ℝ) ^ (-c * (n : ℝ)) * A_tot ^ 2 * (I_col.card : ℝ) * (α2_max * M0) ^ 2 +
          A_tot ^ 2 * α2_max ^ 2 *
            (L_col * M_E ^ 2 * ((n : ℝ) ^ C_col * u + C_col * (2 : ℝ) ^ (-c1 * (n : ℝ))) +
              C_short * L_p * M0 ^ 2))) := by
  have hsplit : ∑ q ∈ Qset, lam q * Delta_Lambda E I q (a_q q) =
      (∑ q ∈ Qset, lam q * Delta_gen (vaughanSmall V) E I q (a_q q)) +
      (∑ q ∈ Qset, lam q * Delta_gen (vaughanTypeI U V) E I q (a_q q)) +
      (∑ q ∈ Qset, lam q * Delta_gen (vaughanTypeII U V) E I q (a_q q)) := by
    have hpt : ∀ q ∈ Qset, lam q * Delta_Lambda E I q (a_q q) =
        lam q * Delta_gen (vaughanSmall V) E I q (a_q q) +
        lam q * Delta_gen (vaughanTypeI U V) E I q (a_q q) +
        lam q * Delta_gen (vaughanTypeII U V) E I q (a_q q) := by
      intro q _; rw [Delta_Lambda_vaughan_split U V E I q (a_q q)]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hsplit, hTypeI_eq, hTypeII_eq]
  have htri1 := norm_add_le
    ((∑ q ∈ Qset, lam q * Delta_gen (vaughanSmall V) E I q (a_q q)) +
      ∑ q ∈ Qset, lam q * ∑ a ∈ Aset, α1 a * ∑ v ∈ P q a, E (a * v))
    (∑ i ∈ I_col, β i * ∑ j ∈ J_row, α2 i j)
  have htri2 := norm_add_le
    (∑ q ∈ Qset, lam q * Delta_gen (vaughanSmall V) E I q (a_q q))
    (∑ q ∈ Qset, lam q * ∑ a ∈ Aset, α1 a * ∑ v ∈ P q a, E (a * v))
  have hSmall : ‖∑ q ∈ Qset, lam q * Delta_gen (vaughanSmall V) E I q (a_q q)‖ ≤
      2 * M0 * ((V : ℝ) * Real.log V) * (∑ q ∈ Qset, (tau (2 * C0) q : ℝ)) := by
    calc ‖∑ q ∈ Qset, lam q * Delta_gen (vaughanSmall V) E I q (a_q q)‖
        ≤ ∑ q ∈ Qset, ‖lam q * Delta_gen (vaughanSmall V) E I q (a_q q)‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ Qset, 2 * M0 * ((V : ℝ) * Real.log V) * (tau (2 * C0) q : ℝ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          rw [norm_mul]
          have h1 := well_factorable_norm_le_tau hQ0 hwf q
          have h2 := vaughan_small_delta_bound hV (hQset q hq) hM0 hE (a := a_q q)
          calc ‖lam q‖ * ‖Delta_gen (vaughanSmall V) E I q (a_q q)‖
              ≤ (tau (2 * C0) q : ℝ) * (2 * M0 * ((V : ℝ) * Real.log V)) :=
                mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg _)
            _ = 2 * M0 * ((V : ℝ) * Real.log V) * (tau (2 * C0) q : ℝ) := mul_comm _ _
      _ = 2 * M0 * ((V : ℝ) * Real.log V) * (∑ q ∈ Qset, (tau (2 * C0) q : ℝ)) := by
          rw [← Finset.mul_sum]
  have hI_bd := high_typeI_box_from_sampler_column_repaired hQ0 hwf hAcard hL hPcard hα1_nn hα1
    hM_E hM0 hShort1_nn hE_box hcol_nn hCol1
  have hII_bd := high_typeII_dispersion_from_sampler_column_repaired (β := β) hJcard hα2_nn hM_E hM0
    hL2_nn hShort2_nn hα2_bd hcol_nn hCol2
  linarith

end DigitSums.H1.Q11751.HighFullRepaired

end

#print axioms DigitSums.H1.Q11751.HighFullRepaired.high_bad_tuple_count_bound_repaired
#print axioms DigitSums.H1.Q11751.HighFullRepaired.high_typeI_box_from_sampler_column_repaired
#print axioms DigitSums.H1.Q11751.HighFullRepaired.high_typeII_dispersion_from_sampler_column_repaired
#print axioms DigitSums.H1.Q11751.HighFullRepaired.prop_high_full_vaughan_assembly_repaired
