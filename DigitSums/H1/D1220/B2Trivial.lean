import Mathlib
import DigitSums.H1.D1220.B2Divisor
import DigitSums.H1.D1220.B2TypeI

/-!
# D1220.B2 — generic trivial bounds for `eq:full-level-wf` / `eq:full-level-unfactored`

The "trivial" estimates used for `ν^♯` and `ν^♭_sm` in the proof of `thm:level-signed`
(Paper 1 v4.3, ll.2014–2021):

* `card_dvd_mod_le`: `#{m ∈ [L,R) : d | m, m ≡ a (q)} ≤ R/(dq) + 1` for `(d,q) = 1`;
* `norm_deltaDisc_le`: `|Δ_{f,F}(q,a)| ≤ Σ_{m≡a} |f| + φ(q)⁻¹ Σ_{(m,q)=1} |f|` for `|F| ≤ 1`;
* `qsum_le`: `Σ_{q ≤ Q} τ_C(q) (X/q + Y/φ(q) + Z) ≤ (X + Y + Z Q)(1 + log Q)^{2C}`;
* `wf_lam_le`: a well-factorable `λ` has `|λ_q| ≤ τ_{C₀}(q)` (take `R = 1`);
* `poly_le_exp`: `n^K ≤ C (b^n)^c`.
-/

namespace D1220.B2

open SpecB1B5 Finset

/-! ## 1. Counting in a progression with a divisibility condition -/

lemma card_dvd_mod_le (d q a L R : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q) (hdq : Nat.Coprime d q) :
    (((Ico L R).filter (fun m => d ∣ m ∧ m % q = a % q)).card : ℝ) ≤ (R : ℝ) / (d * q) + 1 := by
  set S := (Ico L R).filter (fun m => d ∣ m ∧ m % q = a % q)
  have hdq0 : 0 < d * q := Nat.mul_pos hd hq
  have hinj : Set.InjOn (fun m => m / (d * q)) (S : Set ℕ) := by
    intro x hx y hy hxy
    simp only [S, coe_filter, Set.mem_ofPred_eq, mem_Ico] at hx hy
    simp only at hxy
    have h1 : x ≡ y [MOD d] :=
      (Nat.modEq_zero_iff_dvd.2 hx.2.1).trans (Nat.modEq_zero_iff_dvd.2 hy.2.1).symm
    have h2 : x ≡ y [MOD q] := (show x ≡ a [MOD q] from hx.2.2).trans hy.2.2.symm
    have h3 : x ≡ y [MOD d * q] := (Nat.modEq_and_modEq_iff_modEq_mul hdq).1 ⟨h1, h2⟩
    rw [← Nat.div_add_mod x (d * q), ← Nat.div_add_mod y (d * q), hxy, h3]
  have hmaps : Set.MapsTo (fun m => m / (d * q)) (S : Set ℕ) (range (R / (d * q) + 1) : Set ℕ) := by
    intro x hx
    simp only [S, coe_filter, Set.mem_ofPred_eq, mem_Ico] at hx
    simp only [coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hx.1.2.le)
  have hc := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [card_range] at hc
  have h1 : ((R / (d * q) : ℕ) : ℝ) ≤ (R : ℝ) / (d * q) := by
    have := Nat.cast_div_le (m := R) (n := d * q) (α := ℝ)
    push_cast at this; exact this
  calc (S.card : ℝ) ≤ ((R / (d * q) + 1 : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ _ := by push_cast; linarith

/-! ## 2. The trivial bound for `Δ` -/

lemma norm_deltaDisc_le (f : ℕ → ℝ) (F : ℕ → ℂ) (hF : ∀ m, ‖F m‖ ≤ 1) (I : Finset ℕ) (q a : ℕ) :
    ‖deltaDisc f F I q a‖ ≤ ∑ m ∈ I.filter (fun m => m % q = a % q), |f m|
      + (1 / (Nat.totient q : ℝ)) * ∑ m ∈ I.filter (fun m => Nat.Coprime m q), |f m| := by
  have hterm : ∀ m, ‖(f m : ℂ) * F m‖ ≤ |f m| := by
    intro m
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |f m| * ‖F m‖ ≤ |f m| * 1 := mul_le_mul_of_nonneg_left (hF m) (abs_nonneg _)
      _ = |f m| := mul_one _
  unfold deltaDisc
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => hterm m)
  · rw [norm_mul, norm_inv, Complex.norm_natCast, one_div]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => hterm m))
      (by positivity)

/-- Divisor-supported weights: if `|f(m)| ≤ #{x ∈ D : d_x | m}` on `[L,R)` with every `d_x ≥ 1`
prime to `q`, then `|Δ(q,a)| ≤ Σ_x (R/(d_x q) + 1) + φ(q)⁻¹ Σ_x (R/d_x + 1)`. -/
lemma norm_deltaDisc_le_dvd {ι : Type*} (D : Finset ι) (dv : ι → ℕ) (f : ℕ → ℝ) (F : ℕ → ℂ)
    (hF : ∀ m, ‖F m‖ ≤ 1) (L R q a : ℕ) (hq : 1 ≤ q)
    (hD : ∀ x ∈ D, 1 ≤ dv x ∧ Nat.Coprime (dv x) q)
    (hf : ∀ m ∈ Ico L R, |f m| ≤ ∑ x ∈ D, if dv x ∣ m then (1 : ℝ) else 0) :
    ‖deltaDisc f F (Ico L R) q a‖ ≤ (∑ x ∈ D, (R : ℝ) / dv x) / q
      + (∑ x ∈ D, ((R : ℝ) / dv x + 1)) / Nat.totient q + D.card := by
  have key : ∀ (P : ℕ → Prop) [DecidablePred P],
      ∑ m ∈ (Ico L R).filter P, |f m| ≤ ∑ x ∈ D, (((Ico L R).filter (fun m => dv x ∣ m ∧ P m)).card : ℝ) := by
    intro P _
    calc ∑ m ∈ (Ico L R).filter P, |f m|
        ≤ ∑ m ∈ (Ico L R).filter P, ∑ x ∈ D, if dv x ∣ m then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun m hm => hf m (Finset.mem_filter.mp hm).1
      _ = ∑ x ∈ D, ∑ m ∈ (Ico L R).filter P, if dv x ∣ m then (1 : ℝ) else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_boole, Finset.filter_filter]
          congr 2
          ext m; simp only [mem_filter]; tauto
  refine (norm_deltaDisc_le f F hF _ q a).trans ?_
  have hA := key (fun m => m % q = a % q)
  have hB := key (fun m => Nat.Coprime m q)
  have hA' : ∑ x ∈ D, (((Ico L R).filter (fun m => dv x ∣ m ∧ m % q = a % q)).card : ℝ)
      ≤ ∑ x ∈ D, ((R : ℝ) / (dv x * q) + 1) :=
    Finset.sum_le_sum fun x hx => card_dvd_mod_le _ _ _ _ _ (hD x hx).1 hq (hD x hx).2
  have hB' : ∑ x ∈ D, (((Ico L R).filter (fun m => dv x ∣ m ∧ Nat.Coprime m q)).card : ℝ)
      ≤ ∑ x ∈ D, ((R : ℝ) / dv x + 1) := by
    refine Finset.sum_le_sum fun x hx => ?_
    have h := card_dvd_mod_le (dv x) 1 0 L R (hD x hx).1 le_rfl (Nat.coprime_one_right _)
    simp only [Nat.mod_one, and_true, Nat.cast_one, mul_one] at h
    refine le_trans ?_ h
    exact_mod_cast Finset.card_le_card (fun m hm => by
      simp only [mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.1⟩)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (0 : ℝ) ≤ 1 / (Nat.totient q : ℝ) := by positivity
  have e1 : ∑ x ∈ D, ((R : ℝ) / (dv x * q) + 1) = (∑ x ∈ D, (R : ℝ) / dv x) / q + D.card := by
    rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [div_div]
  calc ∑ m ∈ (Ico L R).filter (fun m => m % q = a % q), |f m|
        + 1 / (Nat.totient q : ℝ) * ∑ m ∈ (Ico L R).filter (fun m => Nat.Coprime m q), |f m|
      ≤ ∑ x ∈ D, ((R : ℝ) / (dv x * q) + 1) + 1 / (Nat.totient q : ℝ) * ∑ x ∈ D, ((R : ℝ) / dv x + 1) :=
        add_le_add (hA.trans hA') (mul_le_mul_of_nonneg_left (hB.trans hB') hφ)
    _ = _ := by rw [e1]; ring

/-- Mass bound: `|Δ(q,a)| ≤ M + M/φ(q)` with `M = Σ_{m ∈ I} |f(m)|`. -/
lemma norm_deltaDisc_le_mass (f : ℕ → ℝ) (F : ℕ → ℂ) (hF : ∀ m, ‖F m‖ ≤ 1) (I : Finset ℕ)
    (q a : ℕ) (M : ℝ) (hM : ∑ m ∈ I, |f m| ≤ M) :
    ‖deltaDisc f F I q a‖ ≤ 0 / q + M / Nat.totient q + M := by
  refine (norm_deltaDisc_le f F hF I q a).trans ?_
  have h1 : ∑ m ∈ I.filter (fun m => m % q = a % q), |f m| ≤ M :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => abs_nonneg _) hM
  have h2 : ∑ m ∈ I.filter (fun m => Nat.Coprime m q), |f m| ≤ M :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => abs_nonneg _) hM
  have hφ : (0 : ℝ) ≤ 1 / (Nat.totient q : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left h2 hφ
  rw [zero_div, zero_add, div_eq_mul_one_div M]
  nlinarith

/-! ## 3. The `q`-sum -/

/-- `Σ_{q ≤ Q} τ_C(q) (X/q + Y/φ(q) + Z) ≤ (X + Y + Z Q)(1 + log Q)^{2C}`. -/
theorem qsum_le (Q C : ℕ) (X Y Z : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) :
    ∑ q ∈ Icc 1 Q, (tauK C q : ℝ) * (X / q + Y / Nat.totient q + Z)
      ≤ (X + Y + Z * Q) * Lg Q ^ (2 * C) := by
  have hL : Lg Q ^ C ≤ Lg Q ^ (2 * C) := pow_le_pow_right₀ (one_le_Lg Q) (by omega)
  have h1 := sum_tauK_div_le Q C
  have h2 := sum_tauK_div_totient_le Q C
  have h3 := sum_tauK_le Q C
  have e : ∑ q ∈ Icc 1 Q, (tauK C q : ℝ) * (X / q + Y / Nat.totient q + Z)
      = X * ∑ q ∈ Icc 1 Q, (tauK C q : ℝ) / q + Y * ∑ q ∈ Icc 1 Q, (tauK C q : ℝ) / Nat.totient q
        + Z * ∑ q ∈ Icc 1 Q, (tauK C q : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [e]
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hLp : 0 ≤ Lg Q ^ C := pow_nonneg (Lg_nonneg Q) C
  calc X * ∑ q ∈ Icc 1 Q, (tauK C q : ℝ) / q + Y * ∑ q ∈ Icc 1 Q, (tauK C q : ℝ) / Nat.totient q
        + Z * ∑ q ∈ Icc 1 Q, (tauK C q : ℝ)
      ≤ X * Lg Q ^ (2 * C) + Y * Lg Q ^ (2 * C) + Z * (Q * Lg Q ^ (2 * C)) := by
        gcongr
        · exact h1.trans hL
        · exact h3.trans (mul_le_mul_of_nonneg_left hL hQ)
    _ = _ := by ring

/-- Sum over a filter of `[1, Q]` is at most the full sum for nonnegative terms. -/
lemma sum_filter_le_Icc (Q : ℕ) (P : ℕ → Prop) [DecidablePred P] (g : ℕ → ℝ)
    (hg : ∀ q ∈ Icc 1 Q, 0 ≤ g q) :
    ∑ q ∈ (Icc 1 Q).filter P, g q ≤ ∑ q ∈ Icc 1 Q, g q :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q hq _ => hg q hq

/-! ## 4. Well-factorable weights are divisor bounded -/

lemma wf_lam_le {Q0 : ℝ} {C0 : ℕ} {lam : ℕ → ℂ} (hQ0 : 1 ≤ Q0) (h : IsWellFactorable Q0 C0 lam)
    (q : ℕ) (hq : 1 ≤ q) : ‖lam q‖ ≤ (tauK C0 q : ℝ) := by
  obtain ⟨γ, η, hγ, _, hγb, hηb, hlam⟩ := h 1 Q0 le_rfl hQ0 (one_mul _)
  rw [hlam q hq, dirichletConv, Finset.sum_eq_single 1]
  · rw [Nat.div_one, norm_mul]
    have h1 : ‖γ 1‖ ≤ 1 := by
      have := hγb 1
      rwa [dv_tauK_at_one, Nat.cast_one] at this
    calc ‖γ 1‖ * ‖η q‖ ≤ 1 * ‖η q‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖η q‖ := one_mul _
      _ ≤ _ := hηb q
  · intro d _ hd
    have : γ d = 0 := by
      by_contra hne
      obtain ⟨h1, h2⟩ := hγ d hne
      have : d ≤ 1 := by exact_mod_cast h2
      omega
    rw [this, zero_mul]
  · intro h; exact absurd (Nat.one_mem_divisors.mpr (by omega)) h

/-! ## 5. Polynomial versus exponential -/

/-- `n^K ≤ C (b^n)^c` for all `n ≥ 1`. -/
theorem poly_le_exp {b : ℕ} (hb : 2 ≤ b) (K c : ℝ) (hK : 0 ≤ K) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ K ≤ C * (((b ^ n : ℕ) : ℝ)) ^ c := by
  have hb0 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlb : 0 < Real.log b := Real.log_pos hb0
  set δ : ℝ := c * Real.log b / (K + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨Real.exp (-(K * Real.log δ)), Real.exp_pos _, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : Real.log n ≤ δ * n - Real.log δ := by
    have := Real.log_le_sub_one_of_pos (mul_pos hδ0 hn0)
    rw [Real.log_mul hδ0.ne' hn0.ne'] at this
    linarith
  have hKδ : K * δ ≤ c * Real.log b := by
    rw [hδ, mul_div_assoc']
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_pos hc hlb]
  have hNpos : (0 : ℝ) < ((b ^ n : ℕ) : ℝ) := by positivity
  rw [Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hNpos, ← Real.exp_add, Real.exp_le_exp]
  have hlogN : Real.log ((b ^ n : ℕ) : ℝ) = n * Real.log b := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [hlogN]
  have : K * Real.log n ≤ K * (δ * n - Real.log δ) := mul_le_mul_of_nonneg_left hlog hK
  have h2 : K * δ * n ≤ c * Real.log b * n := mul_le_mul_of_nonneg_right hKδ hn0.le
  nlinarith

/-- Absorption: `K (N n^P / n^{B'} + n^P N^{1-c}) ≤ C N n^{-A}` for `B' ≥ P + A`. -/
theorem absorb {b : ℕ} (hb : 2 ≤ b) (A : ℝ) (hA : 0 < A) (P B' : ℕ) (hB' : (P : ℝ) + A ≤ B')
    (c : ℝ) (hc : 0 < c) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      K * (((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ P / (n : ℝ) ^ B'
        + (n : ℝ) ^ P * ((b ^ n : ℕ) : ℝ) ^ (1 - c))
      ≤ C * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A) := by
  obtain ⟨C1, hC1, h1⟩ := poly_le_exp hb ((P : ℝ) + A) c (by positivity) hc
  refine ⟨K * (1 + C1) + 1, by positivity, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set N : ℝ := ((b ^ n : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; positivity
  have hnA : 0 < (n : ℝ) ^ (-A) := Real.rpow_pos_of_pos hn0 _
  -- first term
  have t1 : N * (n : ℝ) ^ P / (n : ℝ) ^ B' ≤ N * (n : ℝ) ^ (-A) := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hN0.le
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  -- second term
  have t2 : (n : ℝ) ^ P * N ^ (1 - c) ≤ C1 * N * (n : ℝ) ^ (-A) := by
    have h := h1 n hn
    have e1 : (n : ℝ) ^ P = (n : ℝ) ^ ((P : ℝ) + A) * (n : ℝ) ^ (-A) := by
      rw [← Real.rpow_add hn0, add_neg_cancel_right, Real.rpow_natCast]
    have e2 : N ^ (1 - c) = N * N ^ (-c) := by
      rw [Real.rpow_sub hN0, Real.rpow_one, Real.rpow_neg hN0.le, div_eq_mul_inv]
    rw [e1, e2]
    have hNc : 0 < N ^ (-c) := Real.rpow_pos_of_pos hN0 _
    have hNc' : N ^ c * N ^ (-c) = 1 := by
      rw [← Real.rpow_add hN0, add_neg_cancel, Real.rpow_zero]
    calc (n : ℝ) ^ ((P : ℝ) + A) * (n : ℝ) ^ (-A) * (N * N ^ (-c))
        ≤ C1 * N ^ c * (n : ℝ) ^ (-A) * (N * N ^ (-c)) := by
          gcongr
      _ = C1 * N * (n : ℝ) ^ (-A) * (N ^ c * N ^ (-c)) := by ring
      _ = C1 * N * (n : ℝ) ^ (-A) := by rw [hNc', mul_one]
  have hNA : 0 ≤ N * (n : ℝ) ^ (-A) := by positivity
  calc K * (N * (n : ℝ) ^ P / (n : ℝ) ^ B' + (n : ℝ) ^ P * N ^ (1 - c))
      ≤ K * (N * (n : ℝ) ^ (-A) + C1 * N * (n : ℝ) ^ (-A)) := by gcongr
    _ = K * (1 + C1) * (N * (n : ℝ) ^ (-A)) := by ring
    _ ≤ (K * (1 + C1) + 1) * (N * (n : ℝ) ^ (-A)) :=
        mul_le_mul_of_nonneg_right (by linarith) hNA
    _ = _ := by ring

end D1220.B2
