import DigitSums.D12Gowers

/-!
# D12 §2: Gowers–Cauchy–Schwarz on `ℤ/Mℤ` and the interval-to-cyclic transfer

Paper: `papers/D12-block-functions/block_functions.tex`, Lemma `lem:transfer` (first display
\eqref{eq:transfer}). This file discharges the hypothesis `D12Gowers.TransferIneq` of
`DigitSums/D12Gowers.lean`.

* (a) `gcs`: the Gowers–Cauchy–Schwarz inequality on `ℤ/Mℤ` for every `k ≥ 1`, in the
  unnormalised `2^k`-th power form `|⟨(F_ω)_ω⟩|^{2^k} ≤ ∏_ω Λ_k(F_ω)`, and `gcs_shift_le`, the
  form used in the continuous-to-discrete step of D11 §5.3 (Gowers inner product of shifts of one
  function is at most its `2^k`-th power norm).
* (b) `cycLambda_translate`, `cycLambda_char`: invariance of `Λ_k` on `ℤ/Mℤ` under translation
  (all `k`) and under multiplication by a unimodular additive character (`k ≥ 2`).
* (c) `indicator_fourier`, `sum_norm_coef_le`: Fourier expansion of `1_{[0,N)}` on `ℤ/Ñℤ`
  and `Σ_ξ |c(ξ)| ≤ 1 + log Ñ` for `Ñ = (k+2)N`.
* (d) `lemma_transfer`: `TransferIneq k N f` for all `k ≥ 2`, `N ≥ 1`, `f`; hence
  `lemma_transfer_full` and `cor_cyclic_uncond` (Corollary `cor:cyclic` without hypotheses
  beyond power-saving uniformity).
-/

namespace DigitSums
namespace D12GowersCS

open Finset Complex D12Gowers

/-! ### Basic facts on `conjPow` -/

lemma conjPow_mul {k : ℕ} (ω : Fin k → Bool) (a b : ℂ) :
    conjPow ω (a * b) = conjPow ω a * conjPow ω b := by
  unfold conjPow; split_ifs <;> simp

lemma conjPow_conj {k : ℕ} (ω : Fin k → Bool) (a : ℂ) :
    conjPow ω ((starRingEnd ℂ) a) = (starRingEnd ℂ) (conjPow ω a) := by
  unfold conjPow; split_ifs <;> simp

lemma conjPow_sum {k : ℕ} {ι : Type*} (ω : Fin k → Bool) (s : Finset ι) (a : ι → ℂ) :
    conjPow ω (∑ i ∈ s, a i) = ∑ i ∈ s, conjPow ω (a i) := by
  unfold conjPow; split_ifs <;> simp

lemma norm_conjPow {k : ℕ} (ω : Fin k → Bool) (a : ℂ) : ‖conjPow ω a‖ = ‖a‖ := by
  unfold conjPow; split_ifs <;> simp

/-- Splitting a product over `{0,1}^{k+1}` along the first coordinate. -/
lemma prod_cons_split {R : Type*} [CommMonoid R] {k : ℕ} (g : (Fin (k + 1) → Bool) → R) :
    ∏ ω, g ω = (∏ ω' : Fin k → Bool, g (Fin.cons false ω')) *
      ∏ ω' : Fin k → Bool, g (Fin.cons true ω') := by
  rw [← (Fin.consEquiv fun _ => Bool).prod_comp, Fintype.prod_prod_type, Fintype.prod_bool,
    mul_comm]
  rfl

/-- For `k ≥ 1` and `|z| = 1`: `∏_ω C^{|ω|} z = 1`. -/
lemma prod_conjPow_unit {k : ℕ} (hk : 1 ≤ k) (z : ℂ) (hz : ‖z‖ = 1) :
    ∏ ω : Fin k → Bool, conjPow ω z = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [prod_cons_split, ← prod_mul_distrib]
  apply prod_eq_one; intro ω' _
  rw [conjPow_cons_false, conjPow_cons_true, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_conjPow, hz]
  simp

/-! ### (a) Gowers inner product and the Gowers–Cauchy–Schwarz inequality -/

/-- The product `∏_ω C^{|ω|} Φ_ω(x + ω·h)` for a family `Φ` indexed by `{0,1}^k`. -/
noncomputable def hp {k M : ℕ} (Φ : (Fin k → Bool) → ZMod M → ℂ) (x : ZMod M)
    (h : Fin k → ZMod M) : ℂ :=
  ∏ ω, conjPow ω (Φ ω (cycVertex x h ω))

/-- The (unnormalised) Gowers inner product on `ℤ/Mℤ`:
`⟨(F_ω)_ω⟩ = Σ_{x, h} ∏_ω C^{|ω|} F_ω(x + ω·h)`, i.e. `M^{k+1}` times the usual average. -/
noncomputable def gip (k M : ℕ) [NeZero M] (F : (Fin k → Bool) → ZMod M → ℂ) : ℂ :=
  ∑ p : ZMod M × (Fin k → ZMod M), hp F p.1 p.2

/-- `Λ_k(φ) = M^{k+1}‖φ‖_{U^k(ℤ/Mℤ)}^{2^k}` as a real number. -/
noncomputable def lam (k M : ℕ) [NeZero M] (φ : ZMod M → ℂ) : ℝ := (cycLambda k M φ).re

lemma gip_const (k M : ℕ) [NeZero M] (φ : ZMod M → ℂ) :
    gip k M (fun _ => φ) = cycLambda k M φ := rfl

lemma lam_nonneg {k M : ℕ} [NeZero M] (hk : 1 ≤ k) (φ : ZMod M → ℂ) : 0 ≤ lam k M φ := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact (cycLambda_succ_re_nonneg j M φ).1

lemma lam_succ_eq (k M : ℕ) [NeZero M] (φ : ZMod M → ℂ) :
    lam (k + 1) M φ = ∑ h : Fin k → ZMod M, ‖∑ x, halfProd φ x h‖ ^ 2 := by
  unfold lam
  rw [cycLambda_succ_eq, Complex.re_sum]
  simp only [Complex.ofReal_re]

lemma cycVertex_add_base {k M : ℕ} (x a : ZMod M) (h : Fin k → ZMod M) (ω : Fin k → Bool) :
    cycVertex (x + a) h ω = cycVertex x h ω + a := by
  simp only [cycVertex]; ring

lemma hp_succ {k M : ℕ} (F : (Fin (k + 1) → Bool) → ZMod M → ℂ) (x : ZMod M)
    (h : Fin (k + 1) → ZMod M) :
    hp F x h = (starRingEnd ℂ) (hp (fun ω' => F (Fin.cons true ω')) (x + h 0) (Fin.tail h)) *
      hp (fun ω' => F (Fin.cons false ω')) x (Fin.tail h) := by
  unfold hp
  rw [prod_cons_split, mul_comm, map_prod]
  congr 1
  · apply prod_congr rfl; intro ω' _
    rw [conjPow_cons_true, cycVertex_cons]; simp
  · apply prod_congr rfl; intro ω' _
    rw [conjPow_cons_false, cycVertex_cons]; simp

/-- Expansion of `⟨F⟩_{U^{k+1}}` along the first coordinate. -/
lemma gip_succ_expand (k M : ℕ) [NeZero M] (F : (Fin (k + 1) → Bool) → ZMod M → ℂ) :
    gip (k + 1) M F = ∑ x : ZMod M, ∑ h0 : ZMod M, ∑ h' : Fin k → ZMod M,
      (starRingEnd ℂ) (hp (fun ω' => F (Fin.cons true ω')) (x + h0) h') *
        hp (fun ω' => F (Fin.cons false ω')) x h' := by
  unfold gip
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl; intro x _
  rw [← (Fin.consEquiv fun _ => ZMod M).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl; intro h0 _
  apply sum_congr rfl; intro h' _
  rw [hp_succ]
  rfl

/-- Decomposition A: `⟨F⟩_{U^{k+1}} = Σ_{h₀} ⟨(F_{0ω'} · \overline{F_{1ω'}(· + h₀)})_{ω'}⟩_{U^k}`. -/
lemma gip_succ_A (k M : ℕ) [NeZero M] (F : (Fin (k + 1) → Bool) → ZMod M → ℂ) :
    gip (k + 1) M F = ∑ h0 : ZMod M, gip k M (fun ω' t =>
      F (Fin.cons false ω') t * (starRingEnd ℂ) (F (Fin.cons true ω') (t + h0))) := by
  rw [gip_succ_expand, sum_comm]
  apply sum_congr rfl; intro h0 _
  unfold gip
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro h' _
  unfold hp
  rw [mul_comm, map_prod, ← prod_mul_distrib]
  apply prod_congr rfl; intro ω' _
  rw [conjPow_mul, conjPow_conj, cycVertex_add_base]

/-- Decomposition B: `⟨F⟩_{U^{k+1}} = Σ_{h'} A_0(h') \overline{A_1(h')}`. -/
lemma gip_succ_B (k M : ℕ) [NeZero M] (F : (Fin (k + 1) → Bool) → ZMod M → ℂ) :
    gip (k + 1) M F = ∑ h' : Fin k → ZMod M,
      (∑ x, hp (fun ω' => F (Fin.cons false ω')) x h') *
        (starRingEnd ℂ) (∑ y, hp (fun ω' => F (Fin.cons true ω')) y h') := by
  rw [gip_succ_expand]
  have hs : ∀ x : ZMod M, ∑ h0 : ZMod M, ∑ h' : Fin k → ZMod M,
      (starRingEnd ℂ) (hp (fun ω' => F (Fin.cons true ω')) (x + h0) h') *
        hp (fun ω' => F (Fin.cons false ω')) x h' =
      ∑ h' : Fin k → ZMod M, hp (fun ω' => F (Fin.cons false ω')) x h' *
        (starRingEnd ℂ) (∑ y, hp (fun ω' => F (Fin.cons true ω')) y h') := by
    intro x
    rw [sum_comm]
    apply sum_congr rfl; intro h' _
    rw [map_sum, mul_sum]
    apply Fintype.sum_equiv (Equiv.addLeft x)
    intro h0
    simp only [Equiv.coe_addLeft]
    ring
  simp_rw [hs]
  rw [sum_comm]
  apply sum_congr rfl; intro h' _
  rw [sum_mul]

/-- One Cauchy–Schwarz step: if `F_{(0,ν)} = φ₀` and `F_{(1,ν)} = φ₁` for all `ν`, then
`|⟨F⟩_{U^{k+1}}|² ≤ Λ_{k+1}(φ₀) Λ_{k+1}(φ₁)`. -/
lemma cs_step (k M : ℕ) [NeZero M] (F : (Fin (k + 1) → Bool) → ZMod M → ℂ)
    (φ0 φ1 : ZMod M → ℂ) (h0 : ∀ ν, F (Fin.cons false ν) = φ0)
    (h1 : ∀ ν, F (Fin.cons true ν) = φ1) :
    ‖gip (k + 1) M F‖ ^ 2 ≤ lam (k + 1) M φ0 * lam (k + 1) M φ1 := by
  rw [gip_succ_B, lam_succ_eq, lam_succ_eq]
  simp only [h0, h1]
  set A0 : (Fin k → ZMod M) → ℂ := fun h' => ∑ x, halfProd φ0 x h'
  set A1 : (Fin k → ZMod M) → ℂ := fun h' => ∑ x, halfProd φ1 x h'
  have e0 : ∀ h', ∑ x, hp (fun _ => φ0) x h' = A0 h' := fun _ => rfl
  have e1 : ∀ h', ∑ x, hp (fun _ => φ1) x h' = A1 h' := fun _ => rfl
  simp only [e0, e1]
  have hn : ‖∑ h', A0 h' * (starRingEnd ℂ) (A1 h')‖ ≤ ∑ h', ‖A0 h'‖ * ‖A1 h'‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply sum_congr rfl; intro h' _
    rw [norm_mul, Complex.norm_conj]
  calc ‖∑ h', A0 h' * (starRingEnd ℂ) (A1 h')‖ ^ 2 ≤ (∑ h', ‖A0 h'‖ * ‖A1 h'‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ ≤ (∑ h', ‖A0 h'‖ ^ 2) * ∑ h', ‖A1 h'‖ ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _

/-- Hölder's inequality with `2^k` factors, in power form. -/
lemma holder_pow {ι : Type*} (s : Finset ι) :
    ∀ (k : ℕ) (a : ι → (Fin k → Bool) → ℝ), (∀ i ω, 0 ≤ a i ω) →
      (∑ i ∈ s, ∏ ω, a i ω) ^ (2 ^ k) ≤ ∏ ω, ∑ i ∈ s, a i ω ^ (2 ^ k)
  | 0, a, _ => by simp
  | k + 1, a, ha => by
    simp_rw [prod_cons_split (fun ω => a _ ω)]
    rw [prod_cons_split (fun ω => ∑ i ∈ s, a i ω ^ 2 ^ (k + 1))]
    set P : ι → ℝ := fun i => ∏ ω' : Fin k → Bool, a i (Fin.cons false ω')
    set Q : ι → ℝ := fun i => ∏ ω' : Fin k → Bool, a i (Fin.cons true ω')
    have hP : ∀ i, P i ^ 2 = ∏ ω' : Fin k → Bool, a i (Fin.cons false ω') ^ 2 :=
      fun i => (prod_pow _ _ _).symm
    have hQ : ∀ i, Q i ^ 2 = ∏ ω' : Fin k → Bool, a i (Fin.cons true ω') ^ 2 :=
      fun i => (prod_pow _ _ _).symm
    have IHP := holder_pow s k (fun i ω' => a i (Fin.cons false ω') ^ 2)
      (fun i ω' => sq_nonneg _)
    have IHQ := holder_pow s k (fun i ω' => a i (Fin.cons true ω') ^ 2)
      (fun i ω' => sq_nonneg _)
    simp only [← pow_mul, ← pow_succ'] at IHP IHQ
    have hcs : (∑ i ∈ s, P i * Q i) ^ 2 ≤ (∑ i ∈ s, P i ^ 2) * ∑ i ∈ s, Q i ^ 2 :=
      sum_mul_sq_le_sq_mul_sq _ _ _
    calc (∑ i ∈ s, P i * Q i) ^ 2 ^ (k + 1) = ((∑ i ∈ s, P i * Q i) ^ 2) ^ 2 ^ k := by
          rw [← pow_mul, pow_succ, mul_comm]
      _ ≤ ((∑ i ∈ s, P i ^ 2) * ∑ i ∈ s, Q i ^ 2) ^ 2 ^ k :=
          pow_le_pow_left₀ (sq_nonneg _) hcs _
      _ = (∑ i ∈ s, P i ^ 2) ^ 2 ^ k * (∑ i ∈ s, Q i ^ 2) ^ 2 ^ k := mul_pow _ _ _
      _ ≤ _ := by
          simp only [hP, hQ]
          apply mul_le_mul IHP IHQ (pow_nonneg (sum_nonneg fun i _ => prod_nonneg fun ω _ => sq_nonneg _) _)
          apply prod_nonneg; intro ω' _; apply sum_nonneg; intro i _; exact pow_nonneg (ha _ _) _

/-- Hölder in the form used for Gowers–Cauchy–Schwarz: if `u_i^{2^k} ≤ ∏_ω λ_{iω}` then
`(Σ_i u_i)^{2^k} ≤ ∏_ω Σ_i λ_{iω}`. -/
lemma holder_le {ι : Type*} (s : Finset ι) (k : ℕ) (u : ι → ℝ) (l : ι → (Fin k → Bool) → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hl : ∀ i ω, 0 ≤ l i ω) (h : ∀ i ∈ s, u i ^ (2 ^ k) ≤ ∏ ω, l i ω) :
    (∑ i ∈ s, u i) ^ (2 ^ k) ≤ ∏ ω, ∑ i ∈ s, l i ω := by
  have hn : (2 ^ k : ℕ) ≠ 0 := by positivity
  set b : ι → (Fin k → Bool) → ℝ := fun i ω => l i ω ^ (((2 ^ k : ℕ) : ℝ)⁻¹)
  have hb0 : ∀ i ω, 0 ≤ b i ω := fun i ω => Real.rpow_nonneg (hl i ω) _
  have hbp : ∀ i ω, b i ω ^ (2 ^ k) = l i ω := fun i ω => by
    have := Real.rpow_inv_natCast_pow (hl i ω) hn
    simpa [b] using this
  have hub : ∀ i ∈ s, u i ≤ ∏ ω, b i ω := by
    intro i hi
    apply le_of_pow_le_pow_left₀ hn (prod_nonneg fun ω _ => hb0 i ω)
    rw [← prod_pow]
    simp only [hbp]
    exact h i hi
  calc (∑ i ∈ s, u i) ^ (2 ^ k) ≤ (∑ i ∈ s, ∏ ω, b i ω) ^ (2 ^ k) :=
        pow_le_pow_left₀ (sum_nonneg fun i _ => hu i) (sum_le_sum hub) _
    _ ≤ ∏ ω, ∑ i ∈ s, b i ω ^ (2 ^ k) := holder_pow s k b hb0
    _ = ∏ ω, ∑ i ∈ s, l i ω := by simp only [hbp]

/-- **Gowers–Cauchy–Schwarz inequality** on `ℤ/Mℤ`, for every `k ≥ 1` and every family
`(F_ω)_{ω ∈ {0,1}^k}`:
`|Σ_{x,h} ∏_ω C^{|ω|} F_ω(x + ω·h)|^{2^k} ≤ ∏_ω Σ_{x,h} ∏_{ω'} C^{|ω'|} F_ω(x + ω'·h)`,
i.e. `|⟨(F_ω)⟩_{U^k}| ≤ ∏_ω ‖F_ω‖_{U^k(ℤ/Mℤ)}` after dividing by `M^{k+1}`. -/
theorem gcs (k M : ℕ) [NeZero M] (hk : 1 ≤ k) (F : (Fin k → Bool) → ZMod M → ℂ) :
    ‖gip k M F‖ ^ (2 ^ k) ≤ ∏ ω, lam k M (F ω) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction j with
  | zero =>
    have hν : ∀ ν : Fin 0 → Bool, ν = Fin.elim0 := fun ν => funext fun i => i.elim0
    have h := cs_step 0 M F (F (Fin.cons false Fin.elim0)) (F (Fin.cons true Fin.elim0))
      (fun ν => by rw [hν ν]) (fun ν => by rw [hν ν])
    rw [prod_cons_split]
    simpa [Fintype.prod_unique, hν] using h
  | succ j ih =>
    rw [gip_succ_A]
    set G : ZMod M → (Fin (j + 1) → Bool) → ZMod M → ℂ := fun h0 ω' t =>
      F (Fin.cons false ω') t * (starRingEnd ℂ) (F (Fin.cons true ω') (t + h0))
    set u : ZMod M → ℝ := fun h0 => ‖gip (j + 1) M (G h0)‖
    set X : (Fin (j + 1) → Bool) → ℝ := fun ω' => ∑ h0, lam (j + 1) M (G h0 ω')
    have hX0 : ∀ ω', 0 ≤ X ω' := fun ω' => sum_nonneg fun h0 _ => lam_nonneg (by omega) _
    have hhol : (∑ h0, u h0) ^ (2 ^ (j + 1)) ≤ ∏ ω', X ω' :=
      holder_le univ (j + 1) u (fun h0 ω' => lam (j + 1) M (G h0 ω'))
        (fun _ => norm_nonneg _) (fun _ _ => lam_nonneg (by omega) _) (fun h0 _ => ih (G h0))
    -- each `X ω'` is the real part of a Gowers inner product of order `j + 2`
    have hXle : ∀ ω', X ω' ^ 2 ≤
        lam (j + 2) M (F (Fin.cons false ω')) * lam (j + 2) M (F (Fin.cons true ω')) := by
      intro ω'
      set H : (Fin (j + 2) → Bool) → ZMod M → ℂ := fun ω => F (Fin.cons (ω 0) ω')
      have hXH : (X ω' : ℂ).re ≤ ‖gip (j + 2) M H‖ := by
        have : gip (j + 2) M H = ∑ h0, cycLambda (j + 1) M (G h0 ω') := by
          rw [gip_succ_A]
          apply sum_congr rfl; intro h0 _
          rw [← gip_const]
          rfl
        rw [this]
        refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
        simp only [X, lam, Complex.ofReal_re, Complex.re_sum]
      rw [Complex.ofReal_re] at hXH
      have hcs := cs_step (j + 1) M H (F (Fin.cons false ω')) (F (Fin.cons true ω'))
        (fun ν => by simp [H]) (fun ν => by simp [H])
      calc X ω' ^ 2 ≤ ‖gip (j + 2) M H‖ ^ 2 := pow_le_pow_left₀ (hX0 ω') hXH 2
        _ ≤ _ := hcs
    calc ‖∑ h0, gip (j + 1) M (G h0)‖ ^ 2 ^ (j + 2)
        ≤ (∑ h0, u h0) ^ 2 ^ (j + 2) :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
      _ = ((∑ h0, u h0) ^ 2 ^ (j + 1)) ^ 2 := by rw [← pow_mul, ← pow_succ]
      _ ≤ (∏ ω', X ω') ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg (sum_nonneg fun _ _ => norm_nonneg _) _) hhol 2
      _ = ∏ ω', X ω' ^ 2 := (prod_pow _ _ _).symm
      _ ≤ ∏ ω', (lam (j + 2) M (F (Fin.cons false ω')) *
            lam (j + 2) M (F (Fin.cons true ω'))) :=
          prod_le_prod₀ (fun ω' _ => sq_nonneg _) (fun ω' _ => hXle ω')
      _ = ∏ ω, lam (j + 2) M (F ω) := by rw [prod_cons_split (fun ω => lam (j + 2) M (F ω)),
            prod_mul_distrib]

/-- If every `Λ_k(F_ω) ≤ L` then `|⟨F⟩| ≤ L` (`k ≥ 1`). -/
theorem gcs_le (k M : ℕ) [NeZero M] (hk : 1 ≤ k) (F : (Fin k → Bool) → ZMod M → ℂ) (L : ℝ)
    (hL : ∀ ω, lam k M (F ω) ≤ L) : ‖gip k M F‖ ≤ L := by
  have hn : (2 ^ k : ℕ) ≠ 0 := by positivity
  have hL0 : 0 ≤ L := (lam_nonneg hk _).trans (hL (fun _ => false))
  apply le_of_pow_le_pow_left₀ hn hL0
  calc ‖gip k M F‖ ^ (2 ^ k) ≤ ∏ ω, lam k M (F ω) := gcs k M hk F
    _ ≤ ∏ _ω : Fin k → Bool, L :=
        prod_le_prod₀ (fun ω _ => lam_nonneg hk _) (fun ω _ => hL ω)
    _ = L ^ (2 ^ k) := by simp

/-! ### (b) Invariance under translations and characters -/

/-- `Λ_k(φ(· + a)) = Λ_k(φ)` on `ℤ/Mℤ` (every `k`). -/
lemma cycLambda_translate (k M : ℕ) [NeZero M] (φ : ZMod M → ℂ) (a : ZMod M) :
    cycLambda k M (fun t => φ (t + a)) = cycLambda k M φ := by
  unfold cycLambda
  apply Fintype.sum_equiv ((Equiv.addRight a).prodCongr (Equiv.refl _))
  intro p
  unfold cycTerm
  apply prod_congr rfl; intro ω _
  simp only [Equiv.prodCongr_apply, Equiv.coe_addRight, Equiv.coe_refl, Prod.map, id]
  rw [cycVertex_add_base]

/-- `Λ_k(χ φ) = Λ_k(φ)` on `ℤ/Mℤ` for `k ≥ 2` and `χ` a unimodular additive character
(`χ(a + b) = χ(a)χ(b)`, `|χ| = 1`), e.g. `χ(x) = e(ξx/M)`. -/
lemma cycLambda_char (k M : ℕ) [NeZero M] (hk : 2 ≤ k) (χ : ZMod M → ℂ)
    (hmul : ∀ a b, χ (a + b) = χ a * χ b) (hnorm : ∀ a, ‖χ a‖ = 1) (φ : ZMod M → ℂ) :
    cycLambda k M (fun t => χ t * φ t) = cycLambda k M φ := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [cycLambda_succ_eq, cycLambda_succ_eq]
  apply sum_congr rfl; intro h _
  set c : ℂ := ∏ ω : Fin j → Bool, conjPow ω (χ (cycVertex 0 h ω))
  have hc : ‖c‖ = 1 := by
    simp only [c, norm_prod, norm_conjPow, hnorm, prod_const_one]
  have hx : ∀ x, halfProd (fun t => χ t * φ t) x h = c * halfProd φ x h := by
    intro x
    unfold halfProd
    simp only [conjPow_mul, prod_mul_distrib]
    congr 1
    have hv : ∀ ω : Fin j → Bool, cycVertex x h ω = cycVertex 0 h ω + x := by
      intro ω; rw [← cycVertex_add_base, zero_add]
    simp only [hv, hmul, conjPow_mul, prod_mul_distrib]
    rw [prod_conjPow_unit (by omega) _ (hnorm x), mul_one]
  rw [show (∑ x, halfProd (fun t => χ t * φ t) x h) = c * ∑ x, halfProd φ x h by
    simp only [hx, mul_sum], norm_mul, hc, one_mul]

/-- Gowers inner product of translates of one function (`k ≥ 1`):
`|Σ_{x,h} ∏_ω C^{|ω|} φ(x + ω·h + c_ω)| ≤ Λ_k(φ) = M^{k+1}‖φ‖_{U^k(ℤ/Mℤ)}^{2^k}`.
This is the discrete core of the continuous-to-discrete Gowers–Cauchy–Schwarz step of D11 §5.3
(for fixed carries `c_ω`), also invoked in D12 §7. -/
theorem gcs_shift_le (k M : ℕ) [NeZero M] (hk : 1 ≤ k) (φ : ZMod M → ℂ)
    (c : (Fin k → Bool) → ZMod M) :
    ‖gip k M (fun ω t => φ (t + c ω))‖ ≤ lam k M φ := by
  apply gcs_le k M hk _ _ (fun ω => le_of_eq ?_)
  simp only [lam, cycLambda_translate]

/-- Gowers inner product of translates of `φ` twisted by unimodular additive characters
(`k ≥ 2`): `|⟨(χ_ω φ(· + c_ω))_ω⟩| ≤ Λ_k(φ)`. -/
theorem gcs_char_shift_le (k M : ℕ) [NeZero M] (hk : 2 ≤ k) (φ : ZMod M → ℂ)
    (c : (Fin k → Bool) → ZMod M) (χ : (Fin k → Bool) → ZMod M → ℂ)
    (hmul : ∀ ω a b, χ ω (a + b) = χ ω a * χ ω b) (hnorm : ∀ ω a, ‖χ ω a‖ = 1) :
    ‖gip k M (fun ω t => χ ω t * φ (t + c ω))‖ ≤ lam k M φ := by
  apply gcs_le k M (by omega) _ _ (fun ω => le_of_eq ?_)
  simp only [lam]
  rw [cycLambda_char k M hk (χ ω) (hmul ω) (hnorm ω) (fun t => φ (t + c ω)),
    cycLambda_translate]

/-! ### (c) Fourier expansion of `1_{[0,N)}` on `ℤ/Mℤ` and its `L¹` bound -/

/-- `ψ(a) = e(a/M)` on `ℤ/Mℤ` is Mathlib's `ZMod.stdAddChar`. -/
lemma psi_sum {M : ℕ} [NeZero M] {ι : Type*} (s : Finset ι) (a : ι → ZMod M) :
    ZMod.stdAddChar (∑ i ∈ s, a i) = ∏ i ∈ s, ZMod.stdAddChar (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

/-- The Fourier coefficient `c(ξ) = M^{-1} Σ_{0 ≤ h < N} e(-ξh/M)` of `1_{[0,N)}` on `ℤ/Mℤ`. -/
noncomputable def coef (M N : ℕ) [NeZero M] (ξ : ZMod M) : ℂ :=
  (M : ℂ)⁻¹ * ∑ h ∈ range N, ZMod.stdAddChar (-(ξ * (h : ZMod M)))

/-- `1_{[0,N)}` on `ℤ/Mℤ` (residues represented in `[0,M)`). -/
noncomputable def indI (M N : ℕ) [NeZero M] (t : ZMod M) : ℂ := if t.val < N then 1 else 0

/-- Fourier expansion `1_{[0,N)}(t) = Σ_ξ c(ξ) e(ξt/M)` on `ℤ/Mℤ`, `N ≤ M`. -/
theorem indicator_fourier (M N : ℕ) [NeZero M] (hNM : N ≤ M) (t : ZMod M) :
    indI M N t = ∑ ξ : ZMod M, coef M N ξ * ZMod.stdAddChar (ξ * t) := by
  have horth : ∀ b : ZMod M,
      ∑ ξ : ZMod M, ZMod.stdAddChar (ξ * b) = if b = 0 then (M : ℂ) else 0 := by
    intro b
    rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar M), ZMod.card]
    push_cast; rfl
  have hM0 : (M : ℂ) ≠ 0 := by have := NeZero.ne M; exact_mod_cast this
  have step : ∑ ξ : ZMod M, coef M N ξ * ZMod.stdAddChar (ξ * t) =
      (M : ℂ)⁻¹ * ∑ h ∈ range N, ∑ ξ : ZMod M, ZMod.stdAddChar (ξ * (t - (h : ZMod M))) := by
    unfold coef
    simp_rw [mul_assoc, ← mul_sum, sum_mul]
    rw [sum_comm]
    congr 1
    apply sum_congr rfl; intro h _
    apply sum_congr rfl; intro ξ _
    rw [← AddChar.map_add_eq_mul]
    congr 1; ring
  rw [step]
  simp_rw [horth]
  have hcond : ∀ h ∈ range N, (if t - (h : ZMod M) = 0 then (M : ℂ) else 0) =
      if t.val = h then (M : ℂ) else 0 := by
    intro h hh
    rw [mem_range] at hh
    have hiff : t - (h : ZMod M) = 0 ↔ t.val = h := by
      rw [sub_eq_zero]
      constructor
      · rintro rfl; exact ZMod.val_cast_of_lt (by omega)
      · intro ht; rw [← ht, ZMod.natCast_zmod_val]
    simp only [hiff]
  rw [sum_congr rfl hcond, sum_ite_eq, indI]
  simp only [mem_range]
  split_ifs <;> simp [hM0]

lemma norm_stdAddChar {M : ℕ} [NeZero M] (a : ZMod M) : ‖(ZMod.stdAddChar a : ℂ)‖ = 1 :=
  AddChar.norm_apply _ _

/-- The bound `g(j) = 1/(2j)` for `2j ≤ M`, `0` otherwise. -/
noncomputable def gB (M j : ℕ) : ℝ := if 2 * j ≤ M then 1 / (2 * (j : ℝ)) else 0

lemma gB_nonneg (M j : ℕ) : 0 ≤ gB M j := by
  unfold gB; split_ifs <;> positivity

/-- `|c(-ξ)| ≤ N/M` for `ξ = 0` and `|c(-ξ)| ≤ 1/(2 min(m, M-m))` (`m = ξ.val`) otherwise. -/
lemma norm_coef_neg_le (M N : ℕ) [NeZero M] (ξ : ZMod M) :
    ‖coef M N (-ξ)‖ ≤
      if ξ.val = 0 then (N : ℝ) / M else gB M ξ.val + gB M (M - ξ.val) := by
  have hMpos : (0 : ℝ) < M := by have := NeZero.pos M; exact_mod_cast this
  set w : ℂ := ZMod.stdAddChar ξ with hw
  have hgeom : ∑ h ∈ range N, (ZMod.stdAddChar (-(-ξ * (h : ZMod M))) : ℂ) =
      ∑ h ∈ range N, w ^ h := by
    apply sum_congr rfl; intro h _
    rw [hw, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    congr 1; ring
  unfold coef
  rw [hgeom, norm_mul, norm_inv, Complex.norm_natCast]
  split_ifs with h0
  · have : ξ = 0 := (ZMod.val_eq_zero ξ).mp h0
    have hw1 : w = 1 := by rw [hw, this, AddChar.map_zero_eq_one]
    rw [hw1]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast]
    rw [inv_mul_eq_div]
  · set m := ξ.val with hm
    have hmM : m < M := ZMod.val_lt ξ
    have hm1 : 1 ≤ m := by omega
    -- `w = exp(I θ)` with `θ = 2πm/M`
    have hwexp : w = Complex.exp (Complex.I * ((2 * Real.pi * m / M : ℝ) : ℂ)) := by
      rw [hw, show ξ = ((m : ℤ) : ZMod M) by rw [Int.cast_natCast, hm, ZMod.natCast_zmod_val],
        ZMod.stdAddChar_coe]
      congr 1; push_cast; ring
    have hnorm1 : ‖w - 1‖ = 2 * Real.sin (Real.pi * m / M) := by
      rw [hwexp, Complex.norm_exp_I_mul_ofReal_sub_one]
      have hs : 0 ≤ Real.sin (Real.pi * m / M) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        rw [div_le_iff₀ hMpos]
        have : (m : ℝ) ≤ M := by exact_mod_cast hmM.le
        nlinarith [Real.pi_pos]
      rw [show 2 * Real.pi * m / M / 2 = Real.pi * m / M by ring]
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hs]
      norm_num
    -- Jordan's inequality
    have hsin : ∀ d : ℕ, 1 ≤ d → 2 * d ≤ M → Real.sin (Real.pi * d / M) = Real.sin (Real.pi * m / M) →
        2 * (d : ℝ) / M ≤ Real.sin (Real.pi * m / M) := by
      intro d _ hdM hsd
      rw [← hsd]
      have hx0 : 0 ≤ Real.pi * d / M := by positivity
      have hx1 : Real.pi * d / M ≤ Real.pi / 2 := by
        rw [div_le_iff₀ hMpos]
        have : 2 * (d : ℝ) ≤ M := by exact_mod_cast hdM
        nlinarith [Real.pi_pos]
      have := Real.mul_le_sin hx0 hx1
      calc 2 * (d : ℝ) / M = 2 / Real.pi * (Real.pi * d / M) := by
            field_simp
        _ ≤ _ := this
    -- the bound on the geometric sum
    have hgs : ∀ d : ℕ, 1 ≤ d → 2 * (d : ℝ) / M ≤ Real.sin (Real.pi * m / M) →
        (M : ℝ)⁻¹ * ‖∑ h ∈ range N, w ^ h‖ ≤ 1 / (2 * d) := by
      intro d hd hsd
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      have hpos : 0 < ‖w - 1‖ := by
        rw [hnorm1]
        have : 0 < 2 * (d : ℝ) / M := by positivity
        linarith
      have hmul : ‖∑ h ∈ range N, w ^ h‖ * ‖w - 1‖ ≤ 2 := by
        rw [← norm_mul, geom_sum_mul]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, hw, norm_stdAddChar, one_pow, norm_one]; norm_num
      have h1 : ‖∑ h ∈ range N, w ^ h‖ ≤ 2 / ‖w - 1‖ := by
        rw [le_div_iff₀ hpos]; exact hmul
      have h2 : 2 / ‖w - 1‖ ≤ 2 / (4 * d / M) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        rw [hnorm1]
        have : 4 * (d : ℝ) / M = 2 * (2 * d / M) := by ring
        linarith
      calc (M : ℝ)⁻¹ * ‖∑ h ∈ range N, w ^ h‖ ≤ (M : ℝ)⁻¹ * (2 / (4 * d / M)) := by
            gcongr; exact h1.trans h2
        _ = 1 / (2 * d) := by field_simp; ring
    by_cases h2m : 2 * m ≤ M
    · have hb := hgs m hm1 (hsin m hm1 h2m rfl)
      have : gB M m = 1 / (2 * (m : ℝ)) := by simp [gB, h2m]
      rw [this]; linarith [gB_nonneg M (M - m)]
    · have hd1 : 1 ≤ M - m := by omega
      have hd2 : 2 * (M - m) ≤ M := by omega
      have hsym : Real.sin (Real.pi * ((M - m : ℕ) : ℝ) / M) = Real.sin (Real.pi * m / M) := by
        rw [Nat.cast_sub hmM.le, ← Real.sin_pi_sub]
        congr 1; field_simp; ring
      have hb := hgs (M - m) hd1 (hsin (M - m) hd1 hd2 hsym)
      have : gB M (M - m) = 1 / (2 * ((M - m : ℕ) : ℝ)) := by simp [gB, hd2]
      rw [this]; linarith [gB_nonneg M m]

lemma sum_zmod_val {M : ℕ} [NeZero M] (g : ℕ → ℝ) :
    ∑ ξ : ZMod M, g ξ.val = ∑ m ∈ range M, g m := by
  apply Finset.sum_nbij' (fun ξ : ZMod M => ξ.val) (fun m : ℕ => (m : ZMod M))
  · intro ξ _; exact mem_range.2 (ZMod.val_lt ξ)
  · intro m _; exact mem_univ _
  · intro ξ _; exact ZMod.natCast_zmod_val ξ
  · intro m hm; exact ZMod.val_cast_of_lt (mem_range.1 hm)
  · intro ξ _; rfl

/-- `Σ_ξ |c(ξ)| ≤ N/M + 1 + log M - log 2` for `M ≥ 2`. -/
theorem sum_norm_coef_le (M N : ℕ) [NeZero M] (hM2 : 2 ≤ M) :
    ∑ ξ : ZMod M, ‖coef M N ξ‖ ≤ (N : ℝ) / M + 1 + Real.log M - Real.log 2 := by
  set Bd : ℕ → ℝ := fun m => if m = 0 then (N : ℝ) / M else gB M m + gB M (M - m)
  have h1 : ∑ ξ : ZMod M, ‖coef M N ξ‖ ≤ ∑ m ∈ range M, Bd m := by
    rw [← sum_zmod_val Bd,
      ← Fintype.sum_equiv (Equiv.neg (ZMod M)) (fun ξ => ‖coef M N (-ξ)‖) _ (fun ξ => rfl)]
    apply sum_le_sum; intro ξ _
    exact norm_coef_neg_le M N ξ
  have h2 : ∑ m ∈ range M, Bd m = (N : ℝ) / M + 2 * ∑ m ∈ Ico 1 M, gB M m := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    congr 1
    have : ∑ m ∈ Ico 1 M, Bd m = ∑ m ∈ Ico 1 M, (gB M m + gB M (M - m)) := by
      apply sum_congr rfl; intro m hm
      rw [mem_Ico] at hm
      simp only [Bd, show m ≠ 0 by omega, ite_false]
    rw [this, sum_add_distrib, two_mul]
    congr 1
    rw [sum_Ico_reflect _ _ (by omega), show M + 1 - M = 1 by omega, show M + 1 - 1 = M by omega]
  have h3 : ∑ m ∈ Ico 1 M, gB M m = (harmonic (M / 2) : ℝ) / 2 := by
    have hf : ∑ m ∈ Ico 1 M, gB M m = ∑ m ∈ (Ico 1 M).filter (fun m => 2 * m ≤ M),
        1 / (2 * (m : ℝ)) := by
      rw [sum_filter]; rfl
    have hI : (Ico 1 M).filter (fun m => 2 * m ≤ M) = Ico 1 (M / 2 + 1) := by
      ext m; simp only [mem_filter, mem_Ico]; omega
    rw [hf, hI, sum_Ico_eq_sum_range, harmonic]
    push_cast
    rw [sum_div]
    apply sum_congr (by congr 1) ; intro i _
    field_simp
    ring
  have h4 : (harmonic (M / 2) : ℝ) ≤ 1 + Real.log M - Real.log 2 := by
    refine (harmonic_le_one_add_log _).trans ?_
    have hpos : (0 : ℝ) < ((M / 2 : ℕ) : ℝ) := by
      have : 1 ≤ M / 2 := by omega
      exact_mod_cast this
    have hle : ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) / 2 := Nat.cast_div_le
    have := Real.log_le_log hpos hle
    rw [Real.log_div (by positivity) (by norm_num)] at this
    linarith
  calc ∑ ξ : ZMod M, ‖coef M N ξ‖ ≤ ∑ m ∈ range M, Bd m := h1
    _ = (N : ℝ) / M + (harmonic (M / 2) : ℝ) := by rw [h2, h3]; ring
    _ ≤ _ := by linarith

/-- The paper's bound `Σ_ξ |c(ξ)| ≤ 1 + log Ñ` for `Ñ = (k+2)N`, `N ≥ 1`. -/
theorem sum_norm_coef_le_log (k N : ℕ) (hN : 1 ≤ N) [NeZero ((k + 2) * N)] :
    ∑ ξ : ZMod ((k + 2) * N), ‖coef ((k + 2) * N) N ξ‖ ≤
      1 + Real.log (((k + 2) * N : ℕ) : ℝ) := by
  have hM2 : 2 ≤ (k + 2) * N := by nlinarith
  refine (sum_norm_coef_le _ N hM2).trans ?_
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hratio : (N : ℝ) / (((k + 2) * N : ℕ) : ℝ) ≤ 1 / 2 := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ k := by positivity
    nlinarith
  have := Real.log_two_gt_d9
  linarith

/-! ### (d) The transfer inequality -/

/-- Number of translates used at vertex `ω`: `1` at `ω = 0` (where `G(x)` itself is used),
`k + 1` elsewhere. -/
def nq (k : ℕ) (ω : Fin k → Bool) : ℕ := if ω = (fun _ => false) then 1 else k + 1

/-- `Ψ_ω(t) = Σ_{q < nq(ω)} G(t - qN)` on `ℤ/Ñℤ`, `Ñ = (k+2)N`, `G = f 1_{[0,N)}`. -/
noncomputable def Psi (k N : ℕ) (f : ℤ → ℂ) (ω : Fin k → Bool) (t : ZMod ((k + 2) * N)) : ℂ :=
  ∑ q ∈ range (nq k ω), readOn ((k + 2) * N) N f (t - ((q * N : ℕ) : ZMod ((k + 2) * N)))

/-- The summand `∏_j 1_{[0,N)}(h_j) · ∏_ω C^{|ω|} Ψ_ω(x + ω·h)` on `(ℤ/Ñℤ)^{k+1}`. -/
noncomputable def Wt (k N : ℕ) [NeZero ((k + 2) * N)] (f : ℤ → ℂ)
    (p : ZMod ((k + 2) * N) × (Fin k → ZMod ((k + 2) * N))) : ℂ :=
  (∏ j, indI ((k + 2) * N) N (p.2 j)) * ∏ ω, conjPow ω (Psi k N f ω (cycVertex p.1 p.2 ω))

lemma arith_bound (a b k N : ℕ) (ha : a < N) (hb : b ≤ k * (N - 1)) : a + b < (k + 1) * N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hb
  nlinarith

/-- First step of the proof of Lemma transfer: with `x, h_j` represented in `[0,N)`,
`N^{k+1}‖f_per‖^{2^k} = Σ_{(x,h) ∈ (ℤ/Ñℤ)^{k+1}} ∏_j 1_{[0,N)}(h_j) G(x) ∏_{ω ≠ 0} C^{|ω|}
Σ_{q=0}^{k} G(x + ω·h - qN)`. -/
theorem step_lift (k N : ℕ) [NeZero N] [NeZero ((k + 2) * N)] (f : ℤ → ℂ) :
    cycLambda k N (readOn N N f) = ∑ p, Wt k N f p := by
  have hNpos : 0 < N := NeZero.pos N
  have hNM : N ≤ (k + 2) * N := by nlinarith
  let ι : ZMod N → ZMod ((k + 2) * N) := fun y => (y.val : ZMod ((k + 2) * N))
  have hιval : ∀ y, (ι y).val = y.val := fun y =>
    ZMod.val_cast_of_lt (lt_of_lt_of_le (ZMod.val_lt y) hNM)
  have hιback : ∀ t : ZMod ((k + 2) * N), t.val < N → ι ((t.val : ZMod N)) = t := by
    intro t ht
    simp only [ι]
    rw [ZMod.val_cast_of_lt ht, ZMod.natCast_zmod_val]
  let Φ : ZMod N × (Fin k → ZMod N) → ZMod ((k + 2) * N) × (Fin k → ZMod ((k + 2) * N)) :=
    fun p => (ι p.1, fun j => ι (p.2 j))
  have hιinj : Function.Injective ι := by
    intro a b hab
    apply ZMod.val_injective
    rw [← hιval a, ← hιval b, hab]
  have hinj : Function.Injective Φ := by
    intro p p' hpp
    simp only [Φ, Prod.mk.injEq] at hpp
    obtain ⟨h1, h2⟩ := hpp
    apply Prod.ext (hιinj h1)
    funext j
    exact hιinj (congrFun h2 j)
  -- termwise identity
  have hterm : ∀ p, cycTerm (readOn N N f) p.1 p.2 = Wt k N f (Φ p) := by
    rintro ⟨y, h⟩
    unfold Wt cycTerm
    have hI : ∏ j, indI ((k + 2) * N) N (ι (h j)) = 1 := by
      apply prod_eq_one; intro j _
      simp only [indI, hιval, ZMod.val_lt, ite_true]
    simp only [Φ, hI, one_mul]
    apply prod_congr rfl; intro ω _
    congr 1
    set z : ℕ := y.val + ∑ i, if ω i then (h i).val else 0 with hz
    have hzN : cycVertex y h ω = (z : ZMod N) := by
      simp [cycVertex, z, Nat.cast_sum, Nat.cast_ite]
    have hzM : cycVertex (ι y) (fun j => ι (h j)) ω = (z : ZMod ((k + 2) * N)) := by
      simp [cycVertex, z, ι, Nat.cast_sum, Nat.cast_ite]
    have hzlt : z < (k + 1) * N := by
      apply arith_bound _ _ _ _ (ZMod.val_lt y)
      calc ∑ i, (if ω i then (h i).val else 0) ≤ ∑ _i : Fin k, (N - 1) := by
            apply sum_le_sum; intro i _
            have := ZMod.val_lt (h i)
            split_ifs <;> omega
        _ = k * (N - 1) := by simp
    by_cases hω : ω = fun _ => false
    · subst hω
      rw [cycVertex_zero, cycVertex_zero]
      simp only [Psi, nq, ite_true, range_one, sum_singleton, zero_mul, Nat.cast_zero, sub_zero]
      simp only [readOn, hιval]
    · rw [hzN, hzM]
      have hpd := per_decomp k N f (z : ℤ) (by positivity) (by exact_mod_cast hzlt)
      rw [Int.cast_natCast] at hpd
      rw [hpd]
      simp only [Psi, nq, hω, ite_false]
      apply sum_congr rfl; intro q _
      push_cast
      rfl
  -- terms outside the image vanish
  have hzero : ∀ q ∈ univ, q ∉ univ.image Φ → Wt k N f q = 0 := by
    rintro ⟨x, h⟩ _ hq
    by_contra hne
    apply hq
    have hx : x.val < N := by
      by_contra hx
      apply hne
      unfold Wt
      rw [prod_eq_zero (mem_univ (fun _ => false)), mul_zero]
      simp only [cycVertex_zero, Psi, nq, ite_true, range_one, sum_singleton, zero_mul,
        Nat.cast_zero, sub_zero, readOn]
      rw [ind_eq_zero (by omega)]
      unfold conjPow; split_ifs <;> simp
    have hh : ∀ j, (h j).val < N := by
      intro j
      by_contra hj
      apply hne
      unfold Wt
      rw [prod_eq_zero (mem_univ j), zero_mul]
      simp [indI, hj]
    rw [mem_image]
    refine ⟨((x.val : ZMod N), fun j => ((h j).val : ZMod N)), mem_univ _, ?_⟩
    simp only [Φ, hιback x hx, hιback _ (hh _)]
  unfold cycLambda
  rw [sum_congr rfl (fun p _ => hterm p), ← sum_image (fun p _ q _ hpq => hinj hpq)]
  exact sum_subset (subset_univ _) hzero

/-- `(-1)^{|ω|}` in `ℤ/Mℤ`. -/
def sgn {k M : ℕ} (ω : Fin k → Bool) : ZMod M :=
  if Even (univ.filter fun i => ω i = true).card then 1 else -1

lemma sgn_mul_self {k M : ℕ} (ω : Fin k → Bool) : (sgn ω : ZMod M) * sgn ω = 1 := by
  unfold sgn; split_ifs <;> simp

lemma conjPow_psi {k M : ℕ} [NeZero M] (ω : Fin k → Bool) (a : ZMod M) :
    conjPow ω (ZMod.stdAddChar a) = ZMod.stdAddChar (sgn ω * a) := by
  unfold conjPow sgn
  split_ifs
  · simp
  · rw [neg_one_mul, AddChar.map_neg_eq_conj]

/-- Frequencies attached to the vertices: `-Σξ_j` at `ω = 0`, `-ξ_j` at `ω = e_j` (up to the
sign `(-1)^{|ω|}` absorbed by `C^{|ω|}`), `0` elsewhere. -/
def cc {k M : ℕ} (ξ : Fin k → ZMod M) (ω : Fin k → Bool) : ZMod M :=
  sgn ω * ∑ j, ξ j * ((if ω = (fun i => decide (i = j)) then 1 else 0) -
    (if ω = (fun _ => false) then 1 else 0))

/-- `e(Σ_j ξ_j h_j / M) = ∏_ω C^{|ω|} e(c_ω (x + ω·h)/M)`: the phase is a product of characters
of the vertices `x` and `x + h_j`. -/
lemma phase_identity {k M : ℕ} [NeZero M] (ξ : Fin k → ZMod M) (x : ZMod M)
    (h : Fin k → ZMod M) :
    ∏ ω, conjPow ω (ZMod.stdAddChar (cc ξ ω * cycVertex x h ω)) =
      ZMod.stdAddChar (∑ j, ξ j * h j) := by
  simp only [conjPow_psi]
  rw [← psi_sum]
  congr 1
  calc ∑ ω, sgn ω * (cc ξ ω * cycVertex x h ω)
      = ∑ ω, ∑ j, ξ j * ((if ω = (fun i => decide (i = j)) then 1 else 0) -
          (if ω = (fun _ => false) then 1 else 0)) * cycVertex x h ω := by
        apply sum_congr rfl; intro ω _
        simp only [cc]
        rw [← mul_assoc, ← mul_assoc, sgn_mul_self, one_mul, sum_mul]
    _ = ∑ j, ∑ ω, ξ j * ((if ω = (fun i => decide (i = j)) then 1 else 0) -
          (if ω = (fun _ => false) then 1 else 0)) * cycVertex x h ω := sum_comm
    _ = ∑ j, ξ j * h j := by
        apply sum_congr rfl; intro j _
        simp only [mul_sub, sub_mul, sum_sub_distrib, mul_ite, ite_mul, mul_one, mul_zero,
          zero_mul, sum_ite_eq', mem_univ, ite_true, cycVertex_single, cycVertex_zero]
        ring

/-- The family `F_ω(t) = e(c_ω t/M) G(t - q_ω N)` of the multilinear expansion. -/
noncomputable def Fam (k N : ℕ) [NeZero ((k + 2) * N)] (f : ℤ → ℂ)
    (ξ : Fin k → ZMod ((k + 2) * N)) (q : (Fin k → Bool) → ℕ) (ω : Fin k → Bool)
    (t : ZMod ((k + 2) * N)) : ℂ :=
  ZMod.stdAddChar (cc ξ ω * t) * readOn ((k + 2) * N) N f (t - ((q ω * N : ℕ) : ZMod ((k + 2) * N)))

/-- Multilinear expansion: `Σ_p W(p) = Σ_ξ Σ_{(q_ω)} (∏_j c(ξ_j)) ⟨(F^{ξ,q}_ω)_ω⟩`. -/
theorem step_expand (k N : ℕ) [NeZero ((k + 2) * N)] (hNM : N ≤ (k + 2) * N) (f : ℤ → ℂ) :
    ∑ p, Wt k N f p = ∑ ξ : Fin k → ZMod ((k + 2) * N),
      ∑ q ∈ Fintype.piFinset (fun ω => range (nq k ω)),
        (∏ j, coef ((k + 2) * N) N (ξ j)) * gip k ((k + 2) * N) (Fam k N f ξ q) := by
  have hW : ∀ p, Wt k N f p = ∑ ξ : Fin k → ZMod ((k + 2) * N),
      ∑ q ∈ Fintype.piFinset (fun ω => range (nq k ω)),
        (∏ j, coef ((k + 2) * N) N (ξ j)) * hp (Fam k N f ξ q) p.1 p.2 := by
    rintro ⟨x, h⟩
    unfold Wt
    simp only [indicator_fourier _ N hNM]
    rw [Fintype.prod_sum]
    simp only [Psi, conjPow_sum]
    rw [prod_univ_sum, sum_mul_sum]
    apply sum_congr rfl; intro ξ _
    apply sum_congr rfl; intro q _
    rw [prod_mul_distrib, ← psi_sum, ← phase_identity ξ x h, mul_assoc, ← prod_mul_distrib]
    congr 1
    unfold hp Fam
    apply prod_congr rfl; intro ω _
    rw [conjPow_mul]
  simp only [hW]
  rw [sum_comm]
  apply sum_congr rfl; intro ξ _
  rw [sum_comm]
  apply sum_congr rfl; intro q _
  rw [← mul_sum]
  rfl

/-- Each Gowers inner product in the expansion is at most `Λ_k(G) = Ñ^{k+1}‖G‖^{2^k}` (`k ≥ 2`). -/
theorem gip_Fam_le (k N : ℕ) [NeZero ((k + 2) * N)] (hk : 2 ≤ k) (f : ℤ → ℂ)
    (ξ : Fin k → ZMod ((k + 2) * N)) (q : (Fin k → Bool) → ℕ) :
    ‖gip k ((k + 2) * N) (Fam k N f ξ q)‖ ≤ lam k ((k + 2) * N) (readOn ((k + 2) * N) N f) := by
  have := gcs_char_shift_le k ((k + 2) * N) hk (readOn ((k + 2) * N) N f)
    (fun ω => -((q ω * N : ℕ) : ZMod ((k + 2) * N)))
    (fun ω t => ZMod.stdAddChar (cc ξ ω * t))
    (fun ω a b => by rw [mul_add, AddChar.map_add_eq_mul])
    (fun ω a => norm_stdAddChar _)
  have e : Fam k N f ξ q = fun ω t => ZMod.stdAddChar (cc ξ ω * t) *
      readOn ((k + 2) * N) N f (t + -((q ω * N : ℕ) : ZMod ((k + 2) * N))) := by
    funext ω t; simp only [Fam, sub_eq_add_neg]
  rw [e]; exact this

lemma prod_nq (k : ℕ) : ∏ ω : Fin k → Bool, ((nq k ω : ℕ) : ℝ) = ((k : ℝ) + 1) ^ (2 ^ k - 1) := by
  rw [← mul_prod_erase univ _ (mem_univ (fun _ => false))]
  have : ∀ ω ∈ univ.erase (fun _ : Fin k => false), ((nq k ω : ℕ) : ℝ) = (k : ℝ) + 1 := by
    intro ω hω
    simp only [nq, ne_of_mem_erase hω, ite_false]; push_cast; ring
  rw [prod_congr rfl this, prod_const, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fun]
  simp [nq]

/-- **Lemma transfer, first display \eqref{eq:transfer}.**
Paper: D12 §2, Lemma `lem:transfer` (label lem:transfer, eq:transfer): for `k ≥ 2`, `N ≥ 1`
(the paper assumes `N ≥ 2`), `f : [0,N) → ℂ`, `Ñ = (k+2)N`, `f_per` the periodisation of
`f|_{[0,N)}` to `ℤ/Nℤ` and `G = f 1_{[0,N)}` read on `ℤ/Ñℤ`:
`‖f_per‖_{U^k(ℤ/Nℤ)}^{2^k} ≤ (k+2)^{k+1}(k+1)^{2^k-1}(1 + log Ñ)^k ‖G‖_{U^k(ℤ/Ñℤ)}^{2^k}`.
Fully proved (this discharges the hypothesis `D12Gowers.TransferIneq`), following the paper's
proof: lifting (`step_lift`), Fourier expansion of `1_{[0,N)}(h_j)` (`indicator_fourier`), the
multilinear expansion (`step_expand`), Gowers–Cauchy–Schwarz with invariance (`gip_Fam_le`) and
`Σ_ξ|c(ξ)| ≤ 1 + log Ñ` (`sum_norm_coef_le_log`). -/
theorem lemma_transfer (k N : ℕ) (hk : 2 ≤ k) [NeZero N] [NeZero ((k + 2) * N)] (f : ℤ → ℂ) :
    TransferIneq k N f := by
  have hN : 1 ≤ N := NeZero.pos N
  have hNM : N ≤ (k + 2) * N := by nlinarith
  set G := readOn ((k + 2) * N) N f with hG
  set L := 1 + Real.log (((k + 2) * N : ℕ) : ℝ) with hL
  set S := ∑ ξ : ZMod ((k + 2) * N), ‖coef ((k + 2) * N) N ξ‖ with hSdef
  have hS : S ≤ L := sum_norm_coef_le_log k N hN
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => norm_nonneg _
  have hlam0 : 0 ≤ lam k ((k + 2) * N) G := lam_nonneg (by omega) G
  have key : ‖cycLambda k N (readOn N N f)‖ ≤
      ((k : ℝ) + 1) ^ (2 ^ k - 1) * L ^ k * lam k ((k + 2) * N) G := by
    rw [step_lift, step_expand k N hNM]
    calc _ ≤ ∑ ξ : Fin k → ZMod ((k + 2) * N),
          ∑ q ∈ Fintype.piFinset (fun ω => range (nq k ω)),
            (∏ j, ‖coef ((k + 2) * N) N (ξ j)‖) * lam k ((k + 2) * N) G := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun ξ _ =>
            (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_))
          rw [norm_mul, norm_prod]
          exact mul_le_mul_of_nonneg_left (gip_Fam_le k N hk f ξ q)
            (prod_nonneg fun _ _ => norm_nonneg _)
      _ = (∑ ξ : Fin k → ZMod ((k + 2) * N), ∏ j, ‖coef ((k + 2) * N) N (ξ j)‖) *
            (∏ ω : Fin k → Bool, ((nq k ω : ℕ) : ℝ)) * lam k ((k + 2) * N) G := by
          simp only [sum_const, Fintype.card_piFinset, card_range, nsmul_eq_mul, Nat.cast_prod]
          rw [← mul_sum, ← sum_mul]; ring
      _ = S ^ k * ((k : ℝ) + 1) ^ (2 ^ k - 1) * lam k ((k + 2) * N) G := by
          rw [prod_nq, ← Fintype.prod_sum (fun (_ : Fin k) ξ => ‖coef ((k + 2) * N) N ξ‖),
            prod_const, card_univ, Fintype.card_fin]
      _ ≤ L ^ k * ((k : ℝ) + 1) ^ (2 ^ k - 1) * lam k ((k + 2) * N) G := by
          gcongr
      _ = _ := by ring
  have hre := Complex.re_le_norm (cycLambda k N (readOn N N f))
  unfold TransferIneq gowersCycPow
  rw [← hG]
  change (cycLambda k N (readOn N N f)).re / (N : ℝ) ^ (k + 1) ≤
    ((k : ℝ) + 2) ^ (k + 1) * ((k : ℝ) + 1) ^ (2 ^ k - 1) * L ^ k *
      (lam k ((k + 2) * N) G / ((((k + 2) * N : ℕ) : ℝ)) ^ (k + 1))
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ (by positivity)]
  have heq : ((k : ℝ) + 2) ^ (k + 1) * ((k : ℝ) + 1) ^ (2 ^ k - 1) * L ^ k *
      (lam k ((k + 2) * N) G / ((((k + 2) * N : ℕ) : ℝ)) ^ (k + 1)) * (N : ℝ) ^ (k + 1) =
      ((k : ℝ) + 1) ^ (2 ^ k - 1) * L ^ k * lam k ((k + 2) * N) G := by
    push_cast
    rw [mul_pow]
    field_simp
  rw [heq]
  linarith

/-- **Lemma transfer, both displays, unconditionally.** Paper: D12 §2, Lemma `lem:transfer`:
for `k ≥ 2`, `N ≥ 2`, the second display
`‖f_per‖_{U^k(ℤ/Nℤ)} ≤ (2^k(k+1)^{2^k-1})^{1/2^k}(1 + log((k+2)N))^{k/2^k}‖f‖_{U^k[N]}`
(and its `2^k`-th power form). Obtained from `lemma_transfer` and
`D12Gowers.lemma_transfer_consequence`. -/
theorem lemma_transfer_full (k N : ℕ) (hk : 2 ≤ k) (hN : 2 ≤ N) [NeZero N]
    [NeZero ((k + 2) * N)] (f : ℤ → ℂ) :
    gowersCycPow k N (readOn N N f) ≤
        (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ (2 ^ k - 1) *
          (1 + Real.log (((k + 2) * N : ℕ) : ℝ)) ^ k * gowersIntPow k N f ∧
    gowersCyc k N (readOn N N f) ≤
        ((2 : ℝ) ^ k * ((k : ℝ) + 1) ^ (2 ^ k - 1)) ^ ((1 : ℝ) / 2 ^ k) *
          (1 + Real.log (((k + 2) * N : ℕ) : ℝ)) ^ ((k : ℝ) / 2 ^ k) * gowersInt k N f :=
  lemma_transfer_consequence k N hk hN f (lemma_transfer k N hk f)

/-- **Corollary cyclic, unconditionally.** Paper: D12 §2, Corollary `cor:cyclic`: if
`‖f‖_{U^k[N]} ≤ C₀N^{-κ}` for all `N ≥ 1` (power-saving Gowers uniformity, `k ≥ 2`), then for
every `κ' < 2^kκ` there is `C` with `‖f_{per,M}‖_{U^k(ℤ/g^Mℤ)}^{2^k} ≤ C g^{-κ'M}` for all
`M ≥ 1`. As in `D12Gowers.cor_cyclic` it is stated for arbitrary `f : ℤ → ℂ` (the paper's
`f = e(αΦ_r)` is a special case); the transfer hypothesis is now discharged by `lemma_transfer`. -/
theorem cor_cyclic_uncond (g k : ℕ) (hg : 2 ≤ g) (hk : 2 ≤ k) (f : ℤ → ℂ) (κ C₀ : ℝ)
    (hU : ∀ N : ℕ, 1 ≤ N → gowersInt k N f ≤ C₀ * (N : ℝ) ^ (-κ))
    (κ' : ℝ) (hκ' : κ' < 2 ^ k * κ) :
    ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → ∀ [NeZero (g ^ M)],
      gowersCycPow k (g ^ M) (readOn (g ^ M) (g ^ M) f) ≤ C * (g : ℝ) ^ (-(κ' * M)) :=
  cor_cyclic g k hg hk f κ C₀ hU (fun M _ _ _ => lemma_transfer k (g ^ M) hk f) κ' hκ'

end D12GowersCS
end DigitSums

#print axioms DigitSums.D12GowersCS.gcs
#print axioms DigitSums.D12GowersCS.gcs_le
#print axioms DigitSums.D12GowersCS.gcs_shift_le
#print axioms DigitSums.D12GowersCS.gcs_char_shift_le
#print axioms DigitSums.D12GowersCS.cycLambda_translate
#print axioms DigitSums.D12GowersCS.cycLambda_char
#print axioms DigitSums.D12GowersCS.indicator_fourier
#print axioms DigitSums.D12GowersCS.sum_norm_coef_le
#print axioms DigitSums.D12GowersCS.sum_norm_coef_le_log
#print axioms DigitSums.D12GowersCS.step_lift
#print axioms DigitSums.D12GowersCS.step_expand
#print axioms DigitSums.D12GowersCS.lemma_transfer
#print axioms DigitSums.D12GowersCS.lemma_transfer_full
#print axioms DigitSums.D12GowersCS.cor_cyclic_uncond
