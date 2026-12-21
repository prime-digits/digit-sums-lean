import DigitSums.H1.D1220.Q12912.StageIterate

open DigitSums.H1.EndBlock DigitSums.H1.StructDecomp
namespace Q12409
open Finset

/-- `(1-x)^N ≤ t` once `N x ≥ log (1/t)`. -/
lemma geom_small {x t : ℝ} {N : ℕ} (hx1 : x ≤ 1) (ht : 0 < t)
    (hN : Real.log (1 / t) ≤ N * x) : (1 - x) ^ N ≤ t := by
  have h1 : (1 - x) ^ N ≤ (Real.exp (-x)) ^ N :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) N
  have h2 : (Real.exp (-x)) ^ N = Real.exp (-(N * x)) := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have h3 : Real.exp (-(N * x)) ≤ t := by
    have : -(N * x) ≤ Real.log t := by
      have : Real.log (1 / t) = - Real.log t := by rw [one_div, Real.log_inv]
      linarith
    calc Real.exp (-(N * x)) ≤ Real.exp (Real.log t) := Real.exp_le_exp.mpr this
      _ = t := Real.exp_log ht
  linarith

lemma geom_small' {x t s : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (ht : 0 < t)
    (hs : Real.log (1 / t) ≤ s) : (1 - x) ^ (⌈s / x⌉₊ + 1) ≤ t := by
  apply geom_small hx1 ht
  have : s / x ≤ ⌈s / x⌉₊ := Nat.le_ceil _
  have h2 : s ≤ ⌈s / x⌉₊ * x := by
    have := (div_le_iff₀ hx0).mp this; linarith
  push_cast
  nlinarith

lemma one_le_two_log {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) : 1 ≤ 2 * Real.log (2 / δ) := by
  have h2 : Real.log 2 ≤ Real.log (2 / δ) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ h0]; linarith
  have := Real.log_two_gt_d9
  linarith

set_option maxHeartbeats 2000000 in
/-- **Explicit stage parameters.** `K` depends only on `p, b`. -/
theorem stage_params_explicit {p q b : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q) (hrb : p * q ≤ b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ R₁ R₂ a : ℕ,
      ((1 - ((p * q : ℕ) : ℝ) * (1 / (b : ℝ)) ^ 4) +
        ((p * q : ℕ) : ℝ) * (1 / (b : ℝ)) ^ 4 * (1 - (1 / (b : ℝ)) ^ 4)) ^ (R₁ + 1) ≤ δ ^ 4 / 2 ∧
      (1 - (1 / (b : ℝ)) ^ 2) ^ (R₂ + 1) ≤ δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2 ∧
      ((p : ℝ) ^ a)⁻¹ ≤ δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2 * ((p : ℝ) ^ R₂)⁻¹ ∧
      (a : ℝ) + 1 ≤ K * Real.log (2 / δ) := by
  have hb2 : (2 : ℝ) ≤ b := by
    have : 2 ≤ b := le_trans (le_trans hp (Nat.le_mul_of_pos_right p hq)) hrb
    exact_mod_cast this
  have hb0 : (0 : ℝ) < b := by linarith
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hm : (((p * q : ℕ)) : ℝ) ≤ b := by exact_mod_cast hrb
  have hm1 : (1 : ℝ) ≤ ((p * q : ℕ) : ℝ) := by
    have : 1 ≤ p * q := le_trans hq (Nat.le_mul_of_pos_left q (by omega))
    exact_mod_cast this
  set m : ℝ := ((p * q : ℕ) : ℝ) with hmdef
  set ib : ℝ := 1 / (b : ℝ) with hib
  have hib0 : 0 < ib := by positivity
  have hibb : ib * b = 1 := by rw [hib]; field_simp
  have hib1 : ib ≤ 1 / 2 := by rw [hib]; exact one_div_le_one_div_of_le (by norm_num) hb2
  have hlp : 0.5 ≤ Real.log p := by
    have : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
    have := Real.log_two_gt_d9; linarith
  set lp := Real.log p with hlpdef
  set B8 : ℝ := (b : ℝ) ^ 8 with hB8
  set B2 : ℝ := (b : ℝ) ^ 2 with hB2
  have hB8pos : 0 < B8 := by positivity
  have hB2pos : 0 < B2 := by positivity
  have hib8 : ib ^ 8 * B8 = 1 := by
    rw [hB8, ← mul_pow, hibb]; simp
  have hib2 : ib ^ 2 * B2 = 1 := by
    rw [hB2, ← mul_pow, hibb]; simp
  have hib8le : ib ^ 8 ≤ 1 := pow_le_one₀ hib0.le (by linarith)
  have hib2le : ib ^ 2 ≤ 1 := pow_le_one₀ hib0.le (by linarith)
  refine ⟨12 + 2 * ((4 * B8 + 2) + ((4 + (4 * B8 + 2) * lp) * B2 + 2)) * lp, by positivity, ?_⟩
  intro δ hδ0 hδ1
  set L := Real.log (2 / δ) with hL
  have hL1 : 1 ≤ 2 * L := one_le_two_log hδ0 hδ1
  have hL0 : 0 < L := by linarith
  have hx : ∀ s : ℝ, 0 ≤ s → s / ib ^ 8 = s * B8 := fun s _ => by
    field_simp; nlinarith [hib8]
  have hlog4 : Real.log (1 / (δ ^ 4 / 2)) ≤ 4 * L := by
    have : 1 / (δ ^ 4 / 2) ≤ (2 / δ) ^ 4 := by
      rw [div_pow, one_div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hδ0 4]
    calc _ ≤ Real.log ((2 / δ) ^ 4) := Real.log_le_log (by positivity) this
      _ = 4 * L := by rw [Real.log_pow]; push_cast; ring
  have hpow : ∀ N : ℕ, Real.log ((p : ℝ) ^ N) = N * lp := fun N => by rw [Real.log_pow]
  set R₁ : ℕ := ⌈4 * L / ib ^ 8⌉₊ with hR1
  have hR1b : (R₁ : ℝ) ≤ 4 * L * B8 + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * L / ib ^ 8 by positivity)
    have e := hx (4 * L) (by positivity)
    linarith
  have hR1c : (R₁ : ℝ) ≤ (4 * B8 + 2) * L := by nlinarith [hB8pos]
  have h1 : (1 - m * ib ^ 4 + m * ib ^ 4 * (1 - ib ^ 4)) ^ (R₁ + 1) ≤ δ ^ 4 / 2 := by
    have hbase : 1 - m * ib ^ 4 + m * ib ^ 4 * (1 - ib ^ 4) ≤ 1 - ib ^ 8 := by
      have : m * ib ^ 4 * ib ^ 4 ≥ ib ^ 8 := by
        have : ib ^ 8 = 1 * ib ^ 4 * ib ^ 4 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm1 (by positivity)) (by positivity)
      nlinarith
    have hbase0 : 0 ≤ 1 - m * ib ^ 4 + m * ib ^ 4 * (1 - ib ^ 4) := by
      have h4 : m * ib ^ 4 ≤ 1 := by
        calc m * ib ^ 4 ≤ b * ib ^ 4 := mul_le_mul_of_nonneg_right hm (by positivity)
          _ = ib ^ 3 := by
              have : (b:ℝ) * ib ^ 4 = (ib * b) * ib ^ 3 := by ring
              rw [this, hibb, one_mul]
          _ ≤ 1 := pow_le_one₀ hib0.le (by linarith)
      have : 0 ≤ m * ib ^ 4 * (1 - ib ^ 4) := mul_nonneg (by positivity)
        (by have : ib ^ 4 ≤ 1 := pow_le_one₀ hib0.le (by linarith); linarith)
      nlinarith
    calc _ ≤ (1 - ib ^ 8) ^ (R₁ + 1) := pow_le_pow_left₀ hbase0 hbase _
      _ ≤ _ := by
          have := geom_small' (x := ib ^ 8) (t := δ ^ 4 / 2) (s := 4 * L) (by positivity)
            hib8le (by positivity) hlog4
          exact this
  have hlogt2 : Real.log (1 / (δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2)) ≤ 4 * L + R₁ * lp := by
    have : 1 / (δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2) ≤ (2 / δ) ^ 4 * (p : ℝ) ^ R₁ := by
      have e : 1 / (δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2) = 4 * (p : ℝ) ^ R₁ / δ ^ 4 := by
        field_simp; ring
      rw [e, div_pow]
      have : 4 * (p : ℝ) ^ R₁ / δ ^ 4 ≤ 2 ^ 4 / δ ^ 4 * (p : ℝ) ^ R₁ := by
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ (by positivity); nlinarith [pow_pos hp0 R₁]
      exact this
    calc _ ≤ Real.log ((2 / δ) ^ 4 * (p : ℝ) ^ R₁) := Real.log_le_log (by positivity) this
      _ = 4 * L + R₁ * lp := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, hpow]; push_cast; ring
  set R₂ : ℕ := ⌈(4 * L + R₁ * lp) / ib ^ 2⌉₊ with hR2
  have hR2b : (R₂ : ℝ) ≤ (4 * L + R₁ * lp) * B2 + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (4 * L + R₁ * lp) / ib ^ 2 by positivity)
    have e : (4 * L + R₁ * lp) / ib ^ 2 = (4 * L + R₁ * lp) * B2 := by
      field_simp; nlinarith [hib2]
    linarith
  have hR2c : (R₂ : ℝ) ≤ ((4 + (4 * B8 + 2) * lp) * B2 + 2) * L := by
    have : (R₁ : ℝ) * lp ≤ (4 * B8 + 2) * L * lp := mul_le_mul_of_nonneg_right hR1c (by linarith)
    nlinarith [hB2pos]
  have h2 : (1 - ib ^ 2) ^ (R₂ + 1) ≤ δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2 :=
    geom_small' (x := ib ^ 2) (t := δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2) (s := 4 * L + R₁ * lp)
      (by positivity) hib2le (by positivity) hlogt2
  have hlogt3 : Real.log (1 / (δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2 * ((p : ℝ) ^ R₂)⁻¹)) ≤
      4 * L + R₁ * lp + R₂ * lp := by
    have e : 1 / (δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2 * ((p : ℝ) ^ R₂)⁻¹) =
        1 / (δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2) * (p : ℝ) ^ R₂ := by field_simp
    rw [e, Real.log_mul (by positivity) (by positivity), hpow]
    linarith
  set s3 : ℝ := 4 * L + R₁ * lp + R₂ * lp with hs3
  have hs30 : 0 ≤ s3 := by positivity
  set a : ℕ := ⌈s3 / lp⌉₊ with ha
  have hlp0 : 0 < lp := by linarith
  have h3 : ((p : ℝ) ^ a)⁻¹ ≤ δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2 * ((p : ℝ) ^ R₂)⁻¹ := by
    set t3 := δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2 * ((p : ℝ) ^ R₂)⁻¹ with ht3
    have ht30 : 0 < t3 := by positivity
    apply inv_le_of_inv_le₀ ht30
    have hle : s3 ≤ a * lp := by
      have := Nat.le_ceil (s3 / lp)
      have := (div_le_iff₀ hlp0).mp this; linarith
    have : 1 / t3 ≤ (p : ℝ) ^ a := by
      have h1' : 1 / t3 ≤ Real.exp s3 := by
        calc 1 / t3 = Real.exp (Real.log (1 / t3)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp s3 := Real.exp_le_exp.mpr hlogt3
      calc 1 / t3 ≤ Real.exp s3 := h1'
        _ ≤ Real.exp (a * lp) := Real.exp_le_exp.mpr hle
        _ = (p : ℝ) ^ a := by
            rw [show (a : ℝ) * lp = Real.log ((p : ℝ) ^ a) by rw [hpow]]
            exact Real.exp_log (by positivity)
    simpa [one_div] using this
  have hab : (a : ℝ) ≤ s3 / lp + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ s3 / lp by positivity); linarith
  have hab2 : s3 / lp ≤ 2 * s3 := by
    rw [div_le_iff₀ hlp0]; nlinarith
  have hs3b : s3 ≤ (4 + ((4 * B8 + 2) + ((4 + (4 * B8 + 2) * lp) * B2 + 2)) * lp) * L := by
    have : (R₁ : ℝ) * lp + R₂ * lp ≤ ((4 * B8 + 2) + ((4 + (4 * B8 + 2) * lp) * B2 + 2)) * L * lp := by
      have a1 := mul_le_mul_of_nonneg_right hR1c hlp0.le
      have a2 := mul_le_mul_of_nonneg_right hR2c hlp0.le
      nlinarith
    rw [hs3]; nlinarith
  refine ⟨R₁, R₂, a, h1, h2, h3, ?_⟩
  nlinarith


set_option maxHeartbeats 2000000 in
theorem iterate_peel_poly (r b : ℕ) [NeZero r] (hsq : Squarefree r) (hrb : r ≤ b) :
    ∀ (ps : List ℕ), (∀ p ∈ ps, p.Prime ∧ p ∣ r) → ps.Nodup →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ M : ℝ, M ≤ Real.exp (K * Real.log (2 / ε)) ∧ ∀ (n : ℕ) (B : CubData n), ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ)
      (D : ι → CubData n) (f : ι → ℤ),
      (∀ i, ∀ p ∈ ps, (p : ℤ) ∣ f i) ∧
      (∀ i u v w, (D i).A3 u v w = f i * B.A3 u v w) ∧ ∑ i, ‖c i‖ ≤ M ∧
      ‖boxSum r b n B - ∑ i, c i * boxSum r b n (D i)‖ ≤ ε * (b : ℝ) ^ n := by
  intro ps
  induction ps with
  | nil =>
    intro _ _
    refine ⟨0, le_refl _, fun ε hε hε1 => ⟨1, by simp, fun n B =>
      ⟨Unit, inferInstance, fun _ => 1, fun _ => B, fun _ => 1, ?_, ?_, ?_, ?_⟩⟩⟩
    · simp
    · simp
    · simp
    · simp; positivity
  | cons p tl ih =>
    intro hps hnd
    obtain ⟨hp, q, hq⟩ := hps p List.mem_cons_self
    subst hq
    haveI : Fact p.Prime := ⟨hp⟩
    have hpq : Nat.Coprime p q := (Nat.squarefree_mul_iff.mp hsq).1
    have hr0 : p * q ≠ 0 := NeZero.ne _
    haveI : NeZero q := ⟨fun h => hr0 (by simp [h])⟩
    obtain ⟨K, hK0, hK⟩ := ih (fun p' hp' => hps p' (List.mem_cons_of_mem _ hp')) (List.nodup_cons.mp hnd).2
    obtain ⟨K0, hK00, hK0'⟩ := stage_params_explicit hp.two_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) hrb
    have hr1 : (1 : ℝ) ≤ ((p * q : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr0
    have hlm : 0 ≤ Real.log ((p * q : ℕ) : ℝ) := Real.log_nonneg hr1
    set Λ : ℝ := 9 * K0 * Real.log ((p * q : ℕ) : ℝ) with hΛ
    have hΛ0 : 0 ≤ Λ := by positivity
    refine ⟨2 * (Λ + K * (1 + Λ)), by positivity, fun ε hε hε1 => ?_⟩
    have hδ : 0 < ε / 2 := by positivity
    obtain ⟨R₁, R₂, a, h1, h2, h3, hab⟩ := hK0' (ε / 2) hδ (by linarith)
    set M0 : ℝ := ((p * q : ℕ) : ℝ) ^ (9 * (a + 1)) with hM0
    have hM0pos : 1 ≤ M0 := one_le_pow₀ hr1
    set L4 : ℝ := Real.log (2 / (ε / 2)) with hL4
    have hlogM0 : Real.log M0 ≤ Λ * L4 := by
      rw [hM0, Real.log_pow]
      rw [show ((9 * (a + 1) : ℕ) : ℝ) = 9 * ((a : ℝ) + 1) by push_cast; ring]
      have : ((a : ℝ) + 1) ≤ K0 * L4 := hab
      calc (9 * ((a : ℝ) + 1)) * Real.log ((p * q : ℕ) : ℝ)
          ≤ (9 * (K0 * L4)) * Real.log ((p * q : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) hlm
        _ = Λ * L4 := by rw [hΛ]; ring
    have hL40 : 0 ≤ L4 := by
      rw [hL4]; apply Real.log_nonneg
      rw [le_div_iff₀ (by positivity)]; linarith
    have hε'1 : ε / (2 * M0) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    obtain ⟨Mt, hMtb, hMt⟩ := hK (ε / (2 * M0)) (by positivity) hε'1
    have hMt0 : 0 ≤ Mt := by
      obtain ⟨ι, hι, c, D, f, -, -, hm, -⟩ := hMt 0 ⟨fun _ _ _ => 0, fun _ _ => 0, fun _ => 0, 0⟩
      exact le_trans (Finset.sum_nonneg fun i _ => norm_nonneg _) hm
    have hbound : M0 * Mt ≤ Real.exp (2 * (Λ + K * (1 + Λ)) * Real.log (2 / ε)) := by
      have hlog2 : Real.log (2 / (ε / (2 * M0))) = L4 + Real.log M0 := by
        have : 2 / (ε / (2 * M0)) = (2 / (ε / 2)) * M0 := by field_simp
        rw [this, Real.log_mul (by positivity) (by positivity)]
      rw [hlog2] at hMtb
      have hL4le : L4 ≤ 2 * Real.log (2 / ε) := by
        have e : 2 / (ε / 2) = 2 * (2 / ε) := by field_simp
        have hl : Real.log 2 ≤ Real.log (2 / ε) := by
          apply Real.log_le_log (by norm_num); rw [le_div_iff₀ hε]; linarith
        rw [hL4, e, Real.log_mul (by norm_num) (by positivity)]; linarith
      have hM0e : M0 = Real.exp (Real.log M0) := (Real.exp_log (by linarith)).symm
      calc M0 * Mt ≤ Real.exp (Real.log M0) * Real.exp (K * (L4 + Real.log M0)) := by
            rw [← hM0e]; exact mul_le_mul_of_nonneg_left hMtb (by linarith)
        _ = Real.exp (Real.log M0 + K * (L4 + Real.log M0)) := by rw [Real.exp_add]
        _ ≤ Real.exp ((Λ + K * (1 + Λ)) * L4) := by
            apply Real.exp_le_exp.mpr
            nlinarith [mul_le_mul_of_nonneg_left hlogM0 hK0]
        _ ≤ _ := by
            apply Real.exp_le_exp.mpr
            nlinarith [mul_le_mul_of_nonneg_left hL4le (show 0 ≤ Λ + K * (1 + Λ) by positivity)]
    refine ⟨M0 * Mt, hbound, fun n B => ?_⟩
    by_cases hb : (ε / 2) * (b : ℝ) ^ n ≤ ‖boxSum (p * q) b n B‖
    · have hbias : (ε / 2) * (b : ℝ) ^ n ≤
          ‖∑ x : Fin n → Fin b, ee (((B.eval (dv x) : ℤ) : ℝ) / ((p * q : ℕ) : ℝ))‖ := by
        have : ∑ x : Fin n → Fin b, ee (((B.eval (dv x) : ℤ) : ℝ) / ((p * q : ℕ) : ℝ)) =
            boxSum (p * q) b n B := by
          unfold boxSum
          exact Finset.sum_congr rfl fun x _ => ee_intCast_div (p * q) _
        rw [this]; exact hb
      obtain ⟨w, R, B', hR, hw, hA3, hid⟩ :=
        stage_crt hr0 hpq hrb B (ε / 2) hδ.le hbias R₁ R₂ a h1 h2 h3
      choose ι' hι c' D' f' hf' hD'A3 hmass herr using fun u => hMt n (B' u)
      haveI : ∀ u, Fintype (ι' u) := hι
      have hmass' : ∀ u, ∑ i, ‖c' u i‖ ≤ Mt := fun u => by convert hmass u
      have herr' : ∀ u, ‖boxSum (p * q) b n (B' u) - ∑ i, c' u i * boxSum (p * q) b n (D' u i)‖ ≤
          ε / (2 * M0) * (b : ℝ) ^ n := fun u => by convert herr u
      let c : ((Fin R → ZMod (p * q)) × (Fin R → ZMod (p * q))) → ℂ := fun u =>
        (((p * q : ℕ) : ℂ) ^ R)⁻¹ * ∏ j, (ZMod.stdAddChar (-(u.1 j * u.2 j)) : ℂ)
      have hcm : ∑ u, ‖c u‖ = ((p * q : ℕ) : ℝ) ^ R := coef_mass
      have hcM : ((p * q : ℕ) : ℝ) ^ R ≤ M0 := pow_le_pow_right₀ hr1 hR
      have hsum : boxSum (p * q) b n B = ∑ u, c u * boxSum (p * q) b n (B' u) := by
        unfold boxSum
        rw [Finset.sum_congr rfl (fun x _ => hid x), Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
      refine ⟨(Σ u, ι' u), inferInstance, fun v => c v.1 * c' v.1 v.2, fun v => D' v.1 v.2,
        fun v => f' v.1 v.2 * w, ?_, ?_, ?_, ?_⟩
      · intro v p' hp'
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact dvd_mul_of_dvd_right hw _
        · exact dvd_mul_of_dvd_left (hf' v.1 v.2 p' hp') _
      · intro v u1 u2 u3
        rw [hD'A3, hA3, mul_assoc]
      · rw [Fintype.sum_sigma]
        calc ∑ u, ∑ i, ‖c u * c' u i‖
            = ∑ u, ‖c u‖ * ∑ i, ‖c' u i‖ := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => norm_mul _ _
          _ ≤ ∑ u, ‖c u‖ * Mt :=
              Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hmass' u) (norm_nonneg _)
          _ = (∑ u, ‖c u‖) * Mt := by rw [Finset.sum_mul]
          _ ≤ M0 * Mt := by rw [hcm]; exact mul_le_mul_of_nonneg_right hcM hMt0
      · rw [Fintype.sum_sigma]
        have e1 : boxSum (p * q) b n B - ∑ u, ∑ i, c u * c' u i * boxSum (p * q) b n (D' u i) =
            ∑ u, c u * (boxSum (p * q) b n (B' u) - ∑ i, c' u i * boxSum (p * q) b n (D' u i)) := by
          rw [hsum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [mul_sub, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
        calc ‖boxSum (p * q) b n B - ∑ u, ∑ i, c u * c' u i * boxSum (p * q) b n (D' u i)‖
            = ‖∑ u, c u * (boxSum (p * q) b n (B' u) -
                ∑ i, c' u i * boxSum (p * q) b n (D' u i))‖ := by rw [e1]
          _ ≤ ∑ u, ‖c u‖ * (ε / (2 * M0) * (b : ℝ) ^ n) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (herr' u) (norm_nonneg _)
          _ = ((p * q : ℕ) : ℝ) ^ R * (ε / (2 * M0) * (b : ℝ) ^ n) := by
              rw [← Finset.sum_mul, hcm]
          _ ≤ M0 * (ε / (2 * M0) * (b : ℝ) ^ n) := by
              apply mul_le_mul_of_nonneg_right hcM; positivity
          _ = ε / 2 * (b : ℝ) ^ n := by field_simp
          _ ≤ ε * (b : ℝ) ^ n := by
              apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · refine ⟨Empty, inferInstance, fun e => e.elim, fun e => e.elim, fun e => e.elim,
        ?_, ?_, ?_, ?_⟩
      · intro e; exact e.elim
      · intro e; exact e.elim
      · simp; positivity
      · simp
        have := lt_of_not_ge hb
        have hb0 : (0 : ℝ) ≤ (b : ℝ) ^ n := by positivity
        nlinarith


/-- **Polynomial-mass degree reduction.** `r` squarefree, `r ≤ b`: there is `K = K(r,b)` such that for
every `ε ∈ (0,1]` the mass `M ≤ (2/ε)^K` (written `exp (K log (2/ε))`), independent of `n` and `B`. -/
theorem cubic_box_sum_to_quadratic_poly (r b : ℕ) [NeZero r] (hsq : Squarefree r) (hrb : r ≤ b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ M : ℝ, M ≤ Real.exp (K * Real.log (2 / ε)) ∧
      ∀ (n : ℕ) (B : CubData n), ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ)
      (D : ι → CubData n), (∀ i u v w, (D i).A3 u v w = 0) ∧ ∑ i, ‖c i‖ ≤ M ∧
      ‖boxSum r b n B - ∑ i, c i * boxSum r b n (D i)‖ ≤ ε * (b : ℝ) ^ n := by
  have hr0 : r ≠ 0 := NeZero.ne r
  have hnd : r.primeFactorsList.Nodup := (Nat.squarefree_iff_nodup_primeFactorsList hr0).mp hsq
  obtain ⟨K, hK0, hK⟩ := iterate_peel_poly r b hsq hrb r.primeFactorsList
    (fun p hp => (Nat.mem_primeFactorsList hr0).mp hp) hnd
  refine ⟨K, hK0, fun ε hε hε1 => ?_⟩
  obtain ⟨M, hMb, hM⟩ := hK ε hε hε1
  refine ⟨M, hMb, fun n B => ?_⟩
  obtain ⟨ι, hι, c, D, f, hf, hA3, hmass, herr⟩ := hM n B
  have hrf : ∀ i, (r : ℤ) ∣ f i := by
    intro i
    rw [Int.natCast_dvd]
    have := Finset.prod_primes_dvd (s := r.primeFactors) (f i).natAbs
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
      (fun p hp => by
        rw [← Int.natCast_dvd]
        exact hf i p ((Nat.mem_primeFactorsList hr0).mpr
          ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩))
    rwa [Nat.prod_primeFactors_of_squarefree hsq] at this
  refine ⟨ι, hι, c, fun i => { D i with A3 := fun _ _ _ => 0 }, fun i u v w => rfl, hmass, ?_⟩
  have : ∀ i, boxSum r b n (D i) = boxSum r b n { D i with A3 := fun _ _ _ => 0 } := fun i =>
    boxSum_A3_reduce r b n (D i) fun u v w => by rw [hA3]; exact Dvd.dvd.mul_right (hrf i) _
  simp only [← this]
  exact herr

end Q12409

#print axioms Q12409.stage_params_explicit
#print axioms Q12409.iterate_peel_poly
#print axioms Q12409.cubic_box_sum_to_quadratic_poly
