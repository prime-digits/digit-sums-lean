import Mathlib
import DigitSums.H1A.SignedECollLiouA
import DigitSums.H1A.SignedESamplerTypeIMom
/-!
# One square divisor of the collected `λ` bound (`SignedECollLiouD`)

For `1 ≤ d ≤ 2^{W₀}`, the inner sum of the square-divisor expansion of `λ`,
`T(d²) = Σ_{t : d²t ∈ S} μ(t) E(d²t)`, is bounded by `mob_triangle` on `S_d = {t : d²t ∈ S}`
against `E(d² ·)` with `V = 2^{vE}`, rows reindexed `a' = d²a` (so the columns are the sampler's
`col n L U a'`):

* small term `≤ 2 V M₀`;
* Type I by `TauI.typeI_total_mom` with `c_d(a') = (m⋆m)(a'/d²)·1_{d²∣a'}`, block moments
  `ρ₁ = 2(n+3)/d²`, `ρ₂ = (2(n+3)²/d)²` (rows up to `(2^{W₀} V)² = 2^{2vE+2W₀}`);
* Type II by `TauI.typeII_total_mom` with `α_d(a') = μ_{>V}(a'/d²)·1_{d²∣a'}`, `ρ = 2/d`.

Result (`per_d`): `‖T(d²)‖ ≤ 2 V M₀ + (1/d)(t₂ + 2 t₃)`, with `t₂`, `t₃` the Type I and Type II
quantities of `collected_mob`.
-/

namespace SignedE

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler H1ADivisor H1AVaughan
  ColumnCS
open scoped BigOperators

noncomputable section

namespace CollLiou

/-- The two brackets of `collect_num`. -/
def A1 (Q : ColSetting) : ℝ :=
  2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) + (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1)

def A2 (Q : ColSetting) : ℝ :=
  2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) + (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1)

/-- The Type I quantity of `collected_mob`. -/
def t2 (Q : ColSetting) : ℝ :=
  ((Q.P.n : ℝ) + 1) * (Q.P.n * 2 ^ Q.P.n * (2 * ((Q.P.n : ℝ) + 3) * (A1 Q * Q.Zq) +
    24 * (4 ^ Q.P.b * Q.C1) * ((Q.P.n : ℝ) + 3) ^ 3 * Q.Zq))

/-- The Type II quantity of `collected_mob`. -/
def t3 (Q : ColSetting) : ℝ :=
  ((Q.P.n : ℝ) + 1) * (((Q.P.n : ℝ) + 2) ^ 3 * 2 ^ Q.P.n * (A2 Q * Q.Zq))

lemma A1_nonneg (Q : ColSetting) : 0 ≤ A1 Q := by
  have hcm := one_le_colMass Q.P.b Q.P.n Q.Km (by unfold ColSetting.Km; have := Q.hD; omega)
  have := Q.C1_nonneg
  have : (0 : ℝ) ≤ Q.cδ := by positivity
  unfold A1; have : (0 : ℝ) ≤ colMass Q.P.b Q.P.n Q.Km := by linarith
  positivity

lemma A2_nonneg (Q : ColSetting) : 0 ≤ A2 Q := by
  have hcm := one_le_colMass Q.P.b Q.P.n Q.Km (by unfold ColSetting.Km; have := Q.hD; omega)
  have := Q.C1_nonneg
  have : (0 : ℝ) ≤ Q.cδ := by positivity
  unfold A2; have : (0 : ℝ) ≤ colMass Q.P.b Q.P.n Q.Km := by linarith
  positivity

lemma t2_nonneg (Q : ColSetting) : 0 ≤ t2 Q := by
  have := A1_nonneg Q; have := Q.Zq_nonneg; have := Q.C1_nonneg; unfold t2; positivity

lemma t3_nonneg (Q : ColSetting) : 0 ≤ t3 Q := by
  have := A2_nonneg Q; have := Q.Zq_nonneg; unfold t3; positivity

/-- Rows beyond `2^n` have empty columns. -/
lemma col_big_empty (n L U a : ℕ) (ha : 2 ^ n < a) : col n L U a = ∅ := by
  ext b
  simp only [notMem_empty, iff_false]
  intro hb
  obtain ⟨h1, _, h3, _⟩ := col_mem _ _ _ _ hb
  have : a ≤ a * b := Nat.le_mul_of_pos_right a h1
  omega

/-- Dyadic blocks beyond `n` are empty. -/
lemma fib_empty (n i : ℕ) (hi : n < i) :
    (Icc 1 (2 ^ n)).filter (fun x => Nat.log 2 x = i) = ∅ := by
  ext x
  simp only [mem_filter, mem_Icc, notMem_empty, iff_false, not_and]
  intro hx hlog
  have := Nat.log_mono_right (b := 2) hx.2
  rw [Nat.log_pow (by norm_num)] at this
  omega

/-- The column of the reindexed row. -/
lemma row_eq (n L U d a : ℕ) (hd : 1 ≤ d) (ha : 1 ≤ a) (E : ℕ → ℂ) (w : ℕ → ℝ) :
    ∑ b ∈ (Icc 1 (2 ^ n)).filter
        (fun b => a * b ∈ (Icc 1 (2 ^ n)).filter (fun t => d * d * t ∈ oddSet n L U)),
      ((w b : ℝ) : ℂ) * E (d * d * (a * b)) =
    ∑ b ∈ col n L U (d * d * a), ((w b : ℝ) : ℂ) * E (d * d * a * b) := by
  have hset : (Icc 1 (2 ^ n)).filter
        (fun b => a * b ∈ (Icc 1 (2 ^ n)).filter (fun t => d * d * t ∈ oddSet n L U)) =
      col n L U (d * d * a) := by
    ext b
    simp only [col, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hb, _, h⟩
      refine ⟨hb, ?_⟩; rw [mul_assoc]; exact h
    · rintro ⟨hb, h⟩
      refine ⟨hb, ⟨?_, ?_⟩, by rw [← mul_assoc]; exact h⟩
      · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
      · have h1 := ColSetting.oddSet_lt h
        have h2 : a * b ≤ d * d * a * b := by
          rw [mul_assoc (d * d)]
          exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
        omega
  rw [hset]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_assoc (d * d) a b]

variable (Q : ColSetting)

open TauI

/-- **One square divisor `d²` of the collected `λ` bound.** -/
theorem per_d (L U uE vE d : ℕ)
    (hu : (Q.P.E + 1) * Q.P.Wmax + Q.P.F ≤ uE)
    (hv : 3 * Q.P.l + Q.Lam0 + Q.P.W₀ + Q.P.l + 1 ≤ vE)
    (hI2 : 2 * vE + 3 * Q.P.l + Q.Lam0 + 3 * Q.P.W₀ ≤ Q.P.n)
    (huv : uE ≤ vE) (hu1 : Q.u ≤ 1) (hd1 : 1 ≤ d) (hdD : d ≤ 2 ^ Q.P.W₀) :
    ‖∑ t ∈ (Icc 1 (2 ^ Q.P.n)).filter (fun t => d * d * t ∈ oddSet Q.P.n L U),
        ((weightMob t : ℝ) : ℂ) * Q.E (d * d * t)‖ ≤
      2 * (2 ^ vE * Q.M0) + (1 / (d : ℝ)) * (t2 Q + 2 * t3 Q) := by
  have hn1 := Q.n_pos
  have hnR : (1 : ℝ) ≤ Q.P.n := by exact_mod_cast hn1
  have hM0 := Q.hM0
  have hM := Q.hM
  have hZ := Q.Zq_nonneg
  have hC := Q.C1_nonneg
  have hdd : 0 < d * d := Nat.mul_pos hd1 hd1
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hdR0 : (0 : ℝ) < d := by linarith
  obtain ⟨hp1, hp2, hZ2⟩ := pieces Q hu1
  set Sd := (Icc 1 (2 ^ Q.P.n)).filter (fun t => d * d * t ∈ oddSet Q.P.n L U) with hSd
  have hS : ∀ t ∈ Sd, 1 ≤ t ∧ t ≤ 2 ^ Q.P.n := fun t ht => mem_Icc.1 (mem_filter.1 ht).1
  have hEd : ∀ t ∈ Sd, ‖Q.E (d * d * t)‖ ≤ Q.M0 := by
    intro t ht
    have h := (mem_filter.1 ht).2
    simp only [oddSet, mem_filter] at h
    exact Q.hE _ h.1 h.2.2.2
  have hT := mob_triangle (2 ^ vE) (fun x => Q.E (d * d * x)) Sd (2 ^ Q.P.n) hS
  try simp only at hT
  -- small term
  have hsm : ‖∑ t ∈ Sd, ((muLe (2 ^ vE) t : ℝ) : ℂ) * Q.E (d * d * t)‖ ≤ 2 ^ vE * Q.M0 := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ t ∈ Sd, ‖((muLe (2 ^ vE) t : ℝ) : ℂ) * Q.E (d * d * t)‖ ≤
        if t ≤ 2 ^ vE then Q.M0 else 0 := by
      intro t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      split_ifs with h
      · calc |muLe (2 ^ vE) t| * ‖Q.E (d * d * t)‖ ≤ 1 * Q.M0 :=
              mul_le_mul (abs_muLe_le _ t) (hEd t ht) (norm_nonneg _) (by norm_num)
          _ = Q.M0 := one_mul _
      · have : muLe (2 ^ vE) t = 0 := by
          show (if t ≤ 2 ^ vE then ((ArithmeticFunction.moebius t : ℤ) : ℝ) else 0) = 0
          rw [if_neg h]
        rw [this]; simp
    refine (sum_le_sum hpt).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hc : ((Sd.filter (fun t => t ≤ 2 ^ vE)).card : ℝ) ≤ (2 : ℝ) ^ vE := by
      have : Sd.filter (fun t => t ≤ 2 ^ vE) ⊆ Icc 1 (2 ^ vE) := by
        intro t ht
        obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
        exact mem_Icc.2 ⟨(hS t ht1).1, ht2⟩
      have := card_le_card this
      rw [Nat.card_Icc, Nat.add_sub_cancel] at this
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right hc hM0
  -- Type I
  set c : ℕ → ℝ := fun a => (muLe (2 ^ vE) * muLe (2 ^ vE)) a with hc
  set Fr : ℕ → ℝ := fun a => ‖∑ b ∈ col Q.P.n L U a,
      (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) * Q.E (a * b)‖ with hFr
  set cd : ℕ → ℝ := fun x => if d * d ∣ x then c (x / (d * d)) else 0 with hcd
  have hcd_mul : ∀ a, cd (d * d * a) = c a := by
    intro a
    simp only [hcd, if_pos (dvd_mul_right (d * d) a), Nat.mul_div_cancel_left a hdd]
  have hcd_off : ∀ x, ¬ d * d ∣ x → cd x = 0 := by
    intro x hx; simp only [hcd, if_neg hx]
  have hI_eq : ∑ a ∈ Icc 1 (2 ^ Q.P.n), |c a| *
      ‖∑ b ∈ (Icc 1 (2 ^ Q.P.n)).filter (fun b => a * b ∈ Sd),
        (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) * Q.E (d * d * (a * b))‖ =
      ∑ x ∈ Icc 1 (2 ^ Q.P.n), |cd x| * Fr x := by
    have e1 : ∀ a ∈ Icc 1 (2 ^ Q.P.n), |c a| *
        ‖∑ b ∈ (Icc 1 (2 ^ Q.P.n)).filter (fun b => a * b ∈ Sd),
          (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) *
            Q.E (d * d * (a * b))‖ = (fun x => |cd x| * Fr x) (d * d * a) := by
      intro a ha
      simp only [hSd]
      rw [row_eq Q.P.n L U d a hd1 (mem_Icc.1 ha).1 Q.E, hcd_mul]
    rw [sum_congr rfl e1, sum_Icc_mul _ (d * d) hdd (fun x => |cd x| * Fr x) (fun a ha => by
      simp only [hFr, col_big_empty _ _ _ _ ha, sum_empty, norm_zero, mul_zero]),
      ← sum_Icc_dvd _ (d * d) hdd (fun x => |cd x| * Fr x) (fun x hx => by
        simp only [hcd_off x hx, abs_zero, zero_mul])]
  have hAmax : 2 ^ (2 * vE + 2 * Q.P.W₀) ≤ 2 ^ Q.P.n :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsmallI : ∀ i, 2 ^ i ≤ 2 ^ (2 * vE + 2 * Q.P.W₀) →
      i + 3 * Q.P.l + Q.Lam0 + Q.P.W₀ ≤ Q.P.n := by
    intro i hi
    have := (Nat.pow_le_pow_iff_right (by norm_num)).1 hi
    omega
  have hal : ∀ a, a ≤ 2 ^ (2 * vE + 2 * Q.P.W₀) → a * 2 ^ Q.P.l ≤ 2 ^ Q.P.n := by
    intro a ha
    calc a * 2 ^ Q.P.l ≤ 2 ^ (2 * vE + 2 * Q.P.W₀) * 2 ^ Q.P.l := Nat.mul_le_mul_right _ ha
      _ = 2 ^ (2 * vE + 2 * Q.P.W₀ + Q.P.l) := (pow_add 2 _ Q.P.l).symm
      _ ≤ 2 ^ Q.P.n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc0 : ∀ x, 2 ^ (2 * vE + 2 * Q.P.W₀) < x → cd x = 0 := by
    intro x hx
    by_cases hdx : d * d ∣ x
    · obtain ⟨a, rfl⟩ := hdx
      rw [hcd_mul]
      apply muLe_muLe_eq_zero
      by_contra hcon
      push Not at hcon
      have h1 : d * d * a ≤ 2 ^ Q.P.W₀ * 2 ^ Q.P.W₀ * (2 ^ vE * 2 ^ vE) :=
        Nat.mul_le_mul (Nat.mul_le_mul hdD hdD) hcon
      have h2 : 2 ^ Q.P.W₀ * 2 ^ Q.P.W₀ * (2 ^ vE * 2 ^ vE) = 2 ^ (2 * vE + 2 * Q.P.W₀) := by
        ring
      omega
    · exact hcd_off x hdx
  -- block moments of `cd`
  set ρ₁ : ℝ := 2 * ((Q.P.n : ℝ) + 3) / ((d : ℝ) * d) with hρ₁
  set ρ₂ : ℝ := (2 * ((Q.P.n : ℝ) + 3) ^ 2 / d) ^ 2 with hρ₂
  have hB : ∀ i, (((2 * 2 ^ i / (d * d) : ℕ) : ℝ)) ≤ 2 * 2 ^ i / ((d : ℝ) * d) := by
    intro i
    have := natdiv_le (2 * 2 ^ i) (d * d)
    push_cast at this; exact this
  have hHsB : ∀ i, i ≤ Q.P.n → Hs (2 * 2 ^ i / (d * d)) ≤ (Q.P.n : ℝ) + 3 := by
    intro i hi
    have h := Hs_le_n (2 * 2 ^ i / (d * d)) (Q.P.n + 1) (by
      calc 2 * 2 ^ i / (d * d) ≤ 2 * 2 ^ i := Nat.div_le_self _ _
        _ = 2 ^ (i + 1) := by ring
        _ ≤ 2 ^ (Q.P.n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
    push_cast at h; linarith
  have hS1 : ∀ i, ∑ a ∈ (Icc 1 (2 ^ Q.P.n)).filter (fun a => Nat.log 2 a = i), |cd a| ≤
      2 ^ i * ρ₁ := by
    intro i
    by_cases hi : Q.P.n < i
    · rw [fib_empty _ _ hi, sum_empty]; positivity
    push Not at hi
    refine (block_dvd _ (d * d) i hdd (fun x => |cd x|) (fun a => (a.divisors.card : ℝ))
      (fun x => abs_nonneg _) (fun x hx => by simp only [hcd_off x hx, abs_zero])
      (fun a _ => by simp only [hcd_mul]; exact abs_muLe_muLe_le _ a)).trans ?_
    refine (tau_sum_le _).trans ?_
    have hH0 := Hs_nonneg (2 * 2 ^ i / (d * d))
    calc ((2 * 2 ^ i / (d * d) : ℕ) : ℝ) * Hs (2 * 2 ^ i / (d * d))
        ≤ (2 * 2 ^ i / ((d : ℝ) * d)) * ((Q.P.n : ℝ) + 3) :=
          mul_le_mul (hB i) (hHsB i hi) hH0 (by positivity)
      _ = 2 ^ i * ρ₁ := by rw [hρ₁]; ring
  have hS2 : ∀ i, ∑ a ∈ (Icc 1 (2 ^ Q.P.n)).filter (fun a => Nat.log 2 a = i), |cd a| ^ 2 ≤
      2 ^ i * ρ₂ := by
    intro i
    by_cases hi : Q.P.n < i
    · rw [fib_empty _ _ hi, sum_empty]; positivity
    push Not at hi
    refine (block_dvd _ (d * d) i hdd (fun x => |cd x| ^ 2) (fun a => (a.divisors.card : ℝ) ^ 2)
      (fun x => sq_nonneg _) (fun x hx => by simp only [hcd_off x hx, abs_zero]; norm_num)
      (fun a _ => by
        simp only [hcd_mul]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_muLe_muLe_le _ a) 2)).trans ?_
    refine (divisor_sq_sum _).trans ?_
    have hH0 := Hs_nonneg (2 * 2 ^ i / (d * d))
    have hn3 : (1 : ℝ) ≤ (Q.P.n : ℝ) + 3 := by linarith
    calc ((2 * 2 ^ i / (d * d) : ℕ) : ℝ) * Hs (2 * 2 ^ i / (d * d)) ^ 3
        ≤ (2 * 2 ^ i / ((d : ℝ) * d)) * ((Q.P.n : ℝ) + 3) ^ 3 :=
          mul_le_mul (hB i) (pow_le_pow_left₀ hH0 (hHsB i hi) 3) (by positivity) (by positivity)
      _ ≤ (2 * 2 ^ i / ((d : ℝ) * d)) * (2 * ((Q.P.n : ℝ) + 3) ^ 4) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : ((Q.P.n : ℝ) + 3) ^ 3 ≤ ((Q.P.n : ℝ) + 3) ^ 4 :=
            pow_le_pow_right₀ hn3 (by norm_num)
          have : (0 : ℝ) ≤ ((Q.P.n : ℝ) + 3) ^ 3 := by positivity
          linarith
      _ = 2 ^ i * ρ₂ := by rw [hρ₂]; field_simp; try ring
  have hTI := typeI_total_mom Q (2 ^ (2 * vE + 2 * Q.P.W₀)) hAmax hsmallI cd hc0 Fr
    (fun _ => norm_nonneg _)
    (fun a ha => by simp [hFr, col_even_empty _ _ _ _ ha])
    (fun i a _ ho haA hg => Q.row_one i a ho (hal a haA) hg L U)
    (fun a ha1 _ => Q.row_trivial a (by omega) L U
      (fun b => (ArithmeticFunction.zeta : ArithmeticFunction ℝ) b)
      (fun b hb => by
        rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
        split_ifs <;> simp [hnR]))
    ρ₁ ρ₂ (by positivity) (by positivity) hS1 hS2
  have hsq : Q.M0 * Real.sqrt (1 / 2 ^ Q.P.W₀) ≤ Q.Zq :=
    (mul_le_mul_of_nonneg_left (sqrt_inv_pow_le_eps1 _ _) hM0).trans hZ2
  have hsqρ : Real.sqrt ρ₂ = 2 * ((Q.P.n : ℝ) + 3) ^ 2 / d := by
    rw [hρ₂, Real.sqrt_sq (by positivity)]
  have hTI' : ∑ x ∈ Icc 1 (2 ^ Q.P.n), |cd x| * Fr x ≤ (1 / (d : ℝ)) * t2 Q := by
    refine hTI.trans ?_
    have hX : 2 * (Q.M * Q.Bp) + Q.Brest * Q.M0 ≤ A1 Q * Q.Zq := hp1
    have hX0 : 0 ≤ 2 * (Q.M * Q.Bp) + Q.Brest * Q.M0 := by
      have := Q.Bp_nonneg; have := Q.Brest_nonneg; positivity
    have hn3 : (1 : ℝ) ≤ (Q.P.n : ℝ) + 3 := by linarith
    have hρ1d : ρ₁ ≤ (1 / (d : ℝ)) * (2 * ((Q.P.n : ℝ) + 3)) := by
      rw [hρ₁, div_le_iff₀ (by positivity)]
      have : (1 / (d : ℝ)) * (2 * ((Q.P.n : ℝ) + 3)) * ((d : ℝ) * d) =
          2 * ((Q.P.n : ℝ) + 3) * d := by field_simp
      rw [this]; nlinarith
    have k1 : ρ₁ * (2 * (Q.M * Q.Bp) + Q.Brest * Q.M0) ≤
        (1 / (d : ℝ)) * (2 * ((Q.P.n : ℝ) + 3) * (A1 Q * Q.Zq)) := by
      calc ρ₁ * (2 * (Q.M * Q.Bp) + Q.Brest * Q.M0)
          ≤ (1 / (d : ℝ)) * (2 * ((Q.P.n : ℝ) + 3)) * (A1 Q * Q.Zq) :=
            mul_le_mul hρ1d hX hX0 (by positivity)
        _ = _ := by ring
    have k2 : 12 * 4 ^ Q.P.b * Q.C1 * Real.sqrt ρ₂ * Q.M0 * Real.sqrt (1 / 2 ^ Q.P.W₀) ≤
        (1 / (d : ℝ)) * (24 * (4 ^ Q.P.b * Q.C1) * ((Q.P.n : ℝ) + 3) ^ 3 * Q.Zq) := by
      rw [hsqρ]
      have e : 12 * 4 ^ Q.P.b * Q.C1 * (2 * ((Q.P.n : ℝ) + 3) ^ 2 / d) * Q.M0 *
          Real.sqrt (1 / 2 ^ Q.P.W₀) = (1 / (d : ℝ)) * (24 * (4 ^ Q.P.b * Q.C1) *
            ((Q.P.n : ℝ) + 3) ^ 2 * (Q.M0 * Real.sqrt (1 / 2 ^ Q.P.W₀))) := by
        field_simp; ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h3 : ((Q.P.n : ℝ) + 3) ^ 2 ≤ ((Q.P.n : ℝ) + 3) ^ 3 := pow_le_pow_right₀ hn3 (by norm_num)
      have h4 : 0 ≤ Q.M0 * Real.sqrt (1 / 2 ^ Q.P.W₀) := by positivity
      calc 24 * (4 ^ Q.P.b * Q.C1) * ((Q.P.n : ℝ) + 3) ^ 2 * (Q.M0 * Real.sqrt (1 / 2 ^ Q.P.W₀))
          ≤ 24 * (4 ^ Q.P.b * Q.C1) * ((Q.P.n : ℝ) + 3) ^ 3 * Q.Zq := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) hsq h4 (by positivity)
        _ = _ := rfl
    have hsum := add_le_add k1 k2
    have e2 : (1 / (d : ℝ)) * t2 Q = ((Q.P.n : ℝ) + 1) * (Q.P.n * 2 ^ Q.P.n *
        ((1 / (d : ℝ)) * (2 * ((Q.P.n : ℝ) + 3) * (A1 Q * Q.Zq)) +
          (1 / (d : ℝ)) * (24 * (4 ^ Q.P.b * Q.C1) * ((Q.P.n : ℝ) + 3) ^ 3 * Q.Zq))) := by
      unfold t2; ring
    rw [e2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  -- Type II
  set β : ℕ → ℝ := fun b => (muGt (2 ^ vE) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b
    with hβ
  set αd : ℕ → ℝ := fun x => if d * d ∣ x then muGt (2 ^ vE) (x / (d * d)) else 0 with hαd
  have hαd_mul : ∀ a, αd (d * d * a) = muGt (2 ^ vE) a := by
    intro a
    simp only [hαd, if_pos (dvd_mul_right (d * d) a), Nat.mul_div_cancel_left a hdd]
  have hαd_off : ∀ x, ¬ d * d ∣ x → αd x = 0 := by
    intro x hx; simp only [hαd, if_neg hx]
  set G : ℕ → ℂ := fun x => ((αd x : ℝ) : ℂ) * ∑ b ∈ col Q.P.n L U x, ((β b : ℝ) : ℂ) * Q.E (x * b)
    with hG
  have hII_eq : ∑ a ∈ Icc 1 (2 ^ Q.P.n), ((muGt (2 ^ vE) a : ℝ) : ℂ) *
      ∑ b ∈ (Icc 1 (2 ^ Q.P.n)).filter (fun b => a * b ∈ Sd),
        (((muGt (2 ^ vE) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ) *
          Q.E (d * d * (a * b)) =
      ∑ x ∈ Icc 1 (2 ^ Q.P.n), G x := by
    have e1 : ∀ a ∈ Icc 1 (2 ^ Q.P.n), ((muGt (2 ^ vE) a : ℝ) : ℂ) *
        ∑ b ∈ (Icc 1 (2 ^ Q.P.n)).filter (fun b => a * b ∈ Sd),
          (((muGt (2 ^ vE) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ) *
            Q.E (d * d * (a * b)) = G (d * d * a) := by
      intro a ha
      simp only [hSd, hG, hαd_mul]
      rw [row_eq Q.P.n L U d a hd1 (mem_Icc.1 ha).1 Q.E]
    rw [sum_congr rfl e1, sum_Icc_mul _ (d * d) hdd G (fun a ha => by
      simp only [hG, col_big_empty _ _ _ _ ha, sum_empty, mul_zero]),
      ← sum_Icc_dvd _ (d * d) hdd G (fun x hx => by
        simp only [hG, hαd_off x hx, Complex.ofReal_zero, zero_mul])]
  have hBd : ∀ i, (((2 * 2 ^ i / (d * d) : ℕ) : ℝ)) ≤ 2 ^ i * (2 / d) ^ 2 := by
    intro i
    refine (hB i).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ i * (2 / d) ^ 2 * ((d : ℝ) * d) = 4 * 2 ^ i := by field_simp; ring
    rw [this]; have : (0 : ℝ) ≤ 2 ^ i := by positivity
    linarith
  have hBd1 : ∀ i, (((2 * 2 ^ i / (d * d) : ℕ) : ℝ)) ≤ 2 ^ i * (2 / d) := by
    intro i
    refine (hB i).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ i * (2 / d) * ((d : ℝ) * d) = 2 * 2 ^ i * d := by field_simp
    rw [this]; have : (0 : ℝ) ≤ 2 ^ i := by positivity
    nlinarith
  have hαabs : ∀ a, |muGt (2 ^ vE) a| ≤ 1 := fun a => abs_muGt_le_one _ a
  have hSA : ∀ i, ∑ a ∈ (Icc 1 (2 ^ Q.P.n)).filter (fun a => Nat.log 2 a = i),
      ‖((αd a : ℝ) : ℂ)‖ ≤ 2 ^ i * (2 / d) := by
    intro i
    refine (block_dvd _ (d * d) i hdd (fun x => ‖((αd x : ℝ) : ℂ)‖) (fun _ => 1)
      (fun x => norm_nonneg _) (fun x hx => by simp only [hαd_off x hx]; simp)
      (fun a _ => by
        simp only [hαd_mul, Complex.norm_real, Real.norm_eq_abs]; exact hαabs a)).trans ?_
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    exact hBd1 i
  have hSA2 : ∀ i, ∑ a ∈ (Icc 1 (2 ^ Q.P.n)).filter (fun a => Nat.log 2 a = i),
      ‖((αd a : ℝ) : ℂ)‖ ^ 2 ≤ 2 ^ i * (2 / d) ^ 2 := by
    intro i
    refine (block_dvd _ (d * d) i hdd (fun x => ‖((αd x : ℝ) : ℂ)‖ ^ 2) (fun _ => 1)
      (fun x => sq_nonneg _) (fun x hx => by simp only [hαd_off x hx]; simp)
      (fun a _ => by
        simp only [hαd_mul, Complex.norm_real, Real.norm_eq_abs]
        have := hαabs a
        have h0 := abs_nonneg (muGt (2 ^ vE) a)
        nlinarith)).trans ?_
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    exact hBd i
  have hα0 : ∀ a, a ≤ 2 ^ uE → αd a = 0 := by
    intro x hx
    by_cases hdx : d * d ∣ x
    · obtain ⟨a, rfl⟩ := hdx
      rw [hαd_mul]
      apply muGt_eq_zero
      have h1 : a ≤ d * d * a := Nat.le_mul_of_pos_left a hdd
      exact (h1.trans hx).trans (Nat.pow_le_pow_right (by norm_num) huv)
    · exact hαd_off x hdx
  have hTII := typeII_total_mom Q L U uE vE (2 / d) (by positivity) αd β hSA hSA2 hα0
    (fun b => abs_muGt_zeta_le _ b) (fun b hb => muGt_zeta_eq_zero hb) hu hv
  have hTII' : ‖∑ x ∈ Icc 1 (2 ^ Q.P.n), G x‖ ≤ (1 / (d : ℝ)) * (2 * t3 Q) := by
    refine hTII.trans ?_
    have e : (1 / (d : ℝ)) * (2 * t3 Q) = ((Q.P.n : ℝ) + 1) * (((Q.P.n : ℝ) + 2) ^ 3 * (2 / d) *
        2 ^ Q.P.n * (A2 Q * Q.Zq)) := by unfold t3; field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left hp2 (by positivity)
  -- assemble
  refine hT.trans ?_
  rw [hI_eq, hII_eq]
  have := mul_le_mul_of_nonneg_left hsm (by norm_num : (0 : ℝ) ≤ 2)
  have e : (1 / (d : ℝ)) * (t2 Q + 2 * t3 Q) = (1 / (d : ℝ)) * t2 Q + (1 / (d : ℝ)) * (2 * t3 Q) := by
    ring
  rw [e]
  linarith

end CollLiou

end

end SignedE

#print axioms SignedE.CollLiou.per_d
