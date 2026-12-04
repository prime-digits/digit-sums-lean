import DigitSums.D5JtopUtop4

/-!
# D5, Theorem `thm:jtop-Utop` (Theorem U*_top), part 5: one block, all blocks, the theorem

Paper: `papers/D5-prime-plus-integer/prime_plus_integer_every_n.tex`, Theorem `thm:jtop-Utop`.

* `hFw_of_T2`: (T2*) at scale `y` gives the window `30(κ+λ) ≤ 31m` of `prop2_w` whenever
  `2m ≤ y + 5` (the paper's `μ₀ + λ₀ + ρ₃ ≤ (31/30)μ* < (31/60)(y'+5) ≤ (17/30)y' + 3`).
* `cor65_w`, `typeII_L3w`: Corollary 6.5 of MU26 for the pairs of Proposition `prop:jtop-rebalance`
  from (T2*), and the hypothesis of Lemma 6.4′.
* `block_w` ("One block"): for `x' ≥ 2^{300}`, `y' = log₂x'`, (7) with `γ_I` on the type I window
  and (T2*) at `y'`:
  `|Σ_{x'/2<u≤x'} Λ(u)f(u)e(ϑu)| ≤ K' C^{1/2} (log x')⁴ x' 2^{-min(γ_I(0.47y'-2)/2, γ_II(2⌊y'/60⌋)/20)}`
  with `K' = Kblk_r 15 K_II < 1220.43`.
* `thm_jtop_Utop` ("All blocks"): Theorem U*_top as printed, with the constant `4000`.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.D5JtopUtop

open Finset Real DigitSums DigitSums.UstarDefs DigitSums.UstarTools DigitSums.UstarPrimes
open DigitSums.UstarBlock DigitSums.D5JtopRebalance
open ArithmeticFunction ComplexConjugate

/-! ## Type II from (T2*) -/

/-- (T2*) at `y` covers the window of `prop2_w` for `μ = m` whenever `2m ≤ y + 5`. -/
theorem hFw_of_T2 {γ : ℝ → ℝ} {f : ℕ → ℂ} {y : ℝ} (hT : HypT2star γ f y) {m : ℕ}
    (hm : 2 * (m : ℝ) ≤ y + 5) :
    ∀ κ lam : ℕ, κ ≤ 10 * lam → 30 * (κ + lam) ≤ 31 * m → Fpair γ f κ lam := by
  intro κ lam h1 h2
  refine hT κ lam h1 ?_
  have h3 : (30 : ℝ) * ((κ : ℝ) + lam) ≤ 31 * m := by exact_mod_cast h2
  have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  linarith

/-- `prop2_w` in the shape of `UstarPrimes.HypHII`. -/
theorem prop2_w' {C : ℝ} (hC1 : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ = 1) (hcarry : CarryConst C f) {M N : ℝ} (hM : 1 ≤ M) (hMN : M ≤ N)
    (hμν : Mexp M ≤ Mexp N)
    (hFw : ∀ κ lam : ℕ, κ ≤ 10 * lam → 30 * (κ + lam) ≤ 31 * Mexp M → Fpair γ f κ lam)
    (a b : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ) :
    ‖∑ m ∈ dyad M, ∑ n ∈ dyad N, a m * b n * f (m * n) * ee (ϑ * ((m * n : ℕ) : ℝ))‖ ≤
      UstarTypeII.KII * Real.sqrt C * ((Mexp M + Mexp N : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
        (2 : ℝ) ^ (((Mexp M + Mexp N : ℕ) : ℝ) - γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) / 20) :=
  prop2_w hC1 hmono hf hcarry hM hMN hμν hFw ha hb ϑ

/-- **Corollary 6.5 of MU26 for the rebalanced pairs from (T2*)** (copy of
`D5JtopRebalance.cor65_r` with `prop2_w` in place of `(H_II)`): for `PairOKr x μ ν` and (T2*)
at `y = log₂ x`. -/
theorem cor65_w {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ}
    (hγ : Monotone γ) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hc : CarryConst C f)
    (ϑ : ℝ) {x : ℝ} (hT2 : HypT2star γ f (Real.logb 2 x)) {μ ν : ℕ}
    (hpair : PairOKr x μ ν) (b : ℕ → ℂ) (hb : ∀ n, ‖b n‖ ≤ 1) :
    ∑ m ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ),
        ‖∑ n ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν), b n * (f (m * n) * ee (ϑ * ((m * n : ℕ) : ℝ)))‖ ≤
      UstarTypeII.KII * Real.sqrt C * ((μ + 1 + (ν + 1) : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
        (2 : ℝ) ^ (((μ + 1 + (ν + 1) : ℕ) : ℝ) - γ (2 * (((min μ ν + 1) / 15 : ℕ) : ℝ)) / 20) := by
  obtain ⟨hμ1, hν1, hr1, hr2, hs1, hs2⟩ := hpair
  obtain ⟨a, ha, he⟩ := phase (Ioc (2 ^ (μ - 1)) (2 ^ μ)) (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => le_rfl) (fun m => ∑ n ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν), b n * (f (m * n) * ee (ϑ * ((m * n : ℕ) : ℝ))))
  simp only [one_mul] at he
  rw [he]
  have hμR : (1 : ℝ) ≤ μ := by exact_mod_cast hμ1
  have hνR : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
  rcases le_total μ ν with hle | hle
  · have hleR : (μ : ℝ) ≤ ν := by exact_mod_cast hle
    have hW := hFw_of_T2 hT2 (m := Mexp ((2 : ℝ) ^ μ))
      (by rw [Mexp_two_pow]; push_cast; linarith)
    have h := prop2_w' hC hγ hf hc (M := (2 : ℝ) ^ μ) (N := (2 : ℝ) ^ ν)
      (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num) hle)
      (by rw [Mexp_two_pow, Mexp_two_pow]; omega) hW a b ha hb ϑ
    rw [Mexp_two_pow, Mexp_two_pow, dyad_two_pow hμ1, dyad_two_pow hν1] at h
    rw [min_eq_left hle]
    refine le_trans (le_of_eq ?_) h
    congr 1; refine sum_congr rfl (fun m _ => ?_)
    rw [mul_sum]; refine sum_congr rfl (fun n _ => ?_); ring
  · have hleR : (ν : ℝ) ≤ μ := by exact_mod_cast hle
    have hW := hFw_of_T2 hT2 (m := Mexp ((2 : ℝ) ^ ν))
      (by rw [Mexp_two_pow]; push_cast; linarith)
    have h := prop2_w' hC hγ hf hc (M := (2 : ℝ) ^ ν) (N := (2 : ℝ) ^ μ)
      (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num) hle)
      (by rw [Mexp_two_pow, Mexp_two_pow]; omega) hW b a hb ha ϑ
    rw [Mexp_two_pow, Mexp_two_pow, dyad_two_pow hμ1, dyad_two_pow hν1] at h
    rw [min_eq_right hle, show μ + 1 + (ν + 1) = ν + 1 + (μ + 1) by ring]
    refine le_trans (le_of_eq ?_) h
    rw [sum_comm]
    congr 1; refine sum_congr rfl (fun m _ => ?_)
    rw [mul_sum]; refine sum_congr rfl (fun n _ => ?_)
    rw [mul_comm n m]; ring

/-- The hypothesis of Lemma 6.4′ from (T2*) (copy of `D5JtopRebalance.typeII_L3r`). -/
theorem typeII_L3w {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ}
    (hγ : Monotone γ) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hc : CarryConst C f)
    (ϑ : ℝ) {x : ℝ} (hx1 : 1 ≤ x) (hT2 : HypT2star γ f (Real.logb 2 x)) :
    HypL3r (fun k => f k * ee (ϑ * k)) x
      (32 * UstarTypeII.KII * Real.sqrt C * (Real.logb 2 x + 5) ^ (3 / 4 : ℝ) * x *
        decay0 γ x) := by
  intro μ ν hpair b hb
  have h := cor65_w hC hγ hf hc ϑ hT2 hpair b hb
  obtain ⟨hμ1, hν1, hr1, hr2, hs1, hs2⟩ := hpair
  have hx0 : 0 < x := by linarith
  have hL2 : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx1
  have hKII : 0 ≤ UstarTypeII.KII := by have := UstarTypeII.one_le_KII; linarith
  have hp : 0.255 * ((μ : ℝ) + ν) ≤ ((min μ ν : ℕ) : ℝ) := by
    rcases le_total μ ν with hle | hle
    · rw [min_eq_left hle]; exact hr1
    · rw [min_eq_right hle]; linarith
  exact h.trans (typeII_num_r hKII (by linarith) hγ hx0 hL2 hp hs1 hs2)

/-! ## One block -/

/-- The block decay `2^{-min(γ_I(0.47y-2)/2, γ_II(2⌊y/60⌋)/20)}`. -/
noncomputable def decayBlk (γI γII : ℝ → ℝ) (y : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(min (γI (0.47 * y - 2) / 2) (γII (2 * (⌊y / 60⌋₊ : ℝ)) / 20)))

/-- **One block** (D5, proof of Theorem `thm:jtop-Utop`, first part). For `x ≥ 2^{300}`,
`y = log₂ x`, `C ≥ 1`, non-decreasing `γ_I, γ_II`, unimodular `f` with the carry property, (7) with
`γ_I` at all pairs `κ ≤ 0.53y+2`, `λ ≥ 1`, `y < κ+λ ≤ y+2` (`HypT1blk`) and (T2*) at `y`:
`|Σ_{x/2<u≤x} Λ(u)f(u)e(ϑu)| ≤ K' C^{1/2} (log x)⁴ x 2^{-min(γ_I(0.47y-2)/2, γ_II(2⌊y/60⌋)/20)}`,
`K' = 1.889 max(6.33, 8.44·15, 43.25 K_II) < 1220.43`. The paper's type I exponent is
`½γ_I(0.47y-1)`; the Lean pair `κ = min(2μ, ν) ≤ 0.53y + 2` gives `λ > 0.47y - 2` (see the
report), which is enough for the theorem. -/
theorem block_w {C : ℝ} (hC : 1 ≤ C) {γI γII : ℝ → ℝ} (hγI : Monotone γI) (hγII : Monotone γII)
    {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hc : CarryConst C f) {x : ℝ}
    (hx : (2 : ℝ) ^ (300 : ℕ) ≤ x) (hT1 : HypT1blk γI f (Real.logb 2 x))
    (hT2 : HypT2star γII f (Real.logb 2 x)) (ϑ : ℝ) :
    ‖blockSum f x ϑ‖ ≤ Kblk_r 15 UstarTypeII.KII * Real.sqrt C * Real.log x ^ 4 * x *
      decayBlk γI γII (Real.logb 2 x) := by
  have hx1 : 1 ≤ x := le_trans (one_le_pow₀ (by norm_num)) hx
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  have hx10 : (2 : ℝ) ^ (10 : ℕ) ≤ x := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hx
  have hKII : 0 ≤ UstarTypeII.KII := by have := UstarTypeII.one_le_KII; linarith
  set KI : ℝ := 15 with hKIdef
  set KII := UstarTypeII.KII with hKIIdef
  have hsC : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
  set D := decayBlk γI γII (Real.logb 2 x) with hDdef
  have hD : 0 < D := by rw [hDdef]; unfold decayBlk; positivity
  have hDI : (2 : ℝ) ^ (-(γI (0.47 * Real.logb 2 x - 2) / 2)) ≤ D := by
    rw [hDdef]; unfold decayBlk
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (min_le_left _ _))
  have hDII : decay0 γII x ≤ D := by
    rw [hDdef]; unfold decayBlk decay0
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (min_le_right _ _))
  have hL2 : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx1
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx1
  set g : ℕ → ℂ := fun k => f k * ee (ϑ * k) with hg
  set UI := max 3 (4 * KI) * Real.sqrt C * (Real.logb 2 x + 2) ^ 2 * x * D with hUI
  set V := 32 * KII * Real.sqrt C * (Real.logb 2 x + 5) ^ (3 / 4 : ℝ) * x * D with hVdef
  set UII := 12 / π * (1 + Real.log (2 * x)) * V with hUII
  have hV : 0 ≤ V := by rw [hVdef]; positivity
  have hpi := Real.pi_pos
  have hlog2x : 0 ≤ 1 + Real.log (2 * x) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by clear hx; linarith); linarith
  have hUII0 : 0 ≤ UII := by rw [hUII]; positivity
  set U := max UI UII with hU
  have hU0 : 0 ≤ U := le_trans hUII0 (le_max_right _ _)
  have hT1r : HypT1r g x U := by
    intro M h1 h2 t ht
    refine (typeI_T1_w hC hγI hf hc ϑ hx10 hT1 M h1 h2 t ht).trans ((le_trans ?_ (le_max_left _ _)))
    rw [hUI]
    have h60 : (60 : ℝ) ≤ max 3 (4 * KI) := by rw [hKIdef]; norm_num
    gcongr
  have hL3 : HypL3r g x V := by
    intro μ ν hp b hb
    refine (typeII_L3w hC hγII hf hc ϑ hx1 hT2 μ ν hp b hb).trans ?_
    rw [hVdef]; gcongr
  have hT2r : HypT2r g x U :=
    HypT2r_mono (HypT2r_of_L3r g hx hV hL3) (le_max_right _ _)
  have hmain := lemma1_r g hx10 hU0 hT1r hT2r
  have hbs : blockSum f x ϑ = ∑ n ∈ dyad x, (Λ n : ℂ) * g n := by
    unfold blockSum dyad; refine sum_congr rfl (fun n _ => ?_); simp only [hg]; ring
  rw [hbs]
  set Km := max 6.33 (max (8.44 * KI) (43.25 * KII)) with hKm
  have hUle : U ≤ Km * Real.sqrt C * Real.log x ^ 2 * x * D := by
    apply max_le
    · have h := typeI_factor_r (KI := KI) hx
      have hle : max 6.33 (8.44 * KI) ≤ Km := max_le (le_max_left _ _)
        ((le_max_left _ _).trans (le_max_right _ _))
      calc UI = (max 3 (4 * KI) * (Real.logb 2 x + 2) ^ 2) * (Real.sqrt C * x * D) := by
            rw [hUI]; ring
        _ ≤ (max 6.33 (8.44 * KI) * Real.log x ^ 2) * (Real.sqrt C * x * D) :=
            mul_le_mul_of_nonneg_right h (by positivity)
        _ ≤ (Km * Real.log x ^ 2) * (Real.sqrt C * x * D) := by gcongr
        _ = _ := by ring
    · have h := typeII_factor_r hx
      have hle : 43.25 * KII ≤ Km := (le_max_right _ _).trans (le_max_right _ _)
      calc UII = (12 / π * (1 + Real.log (2 * x)) * (32 * (Real.logb 2 x + 5) ^ (3 / 4 : ℝ))) *
              (KII * Real.sqrt C * x * D) := by rw [hUII, hVdef]; ring
        _ ≤ (43.25 * Real.log x ^ 2) * (KII * Real.sqrt C * x * D) :=
            mul_le_mul_of_nonneg_right h (by positivity)
        _ = (43.25 * KII) * Real.log x ^ 2 * (Real.sqrt C * x * D) := by ring
        _ ≤ Km * Real.log x ^ 2 * (Real.sqrt C * x * D) := by gcongr
        _ = _ := by ring
  have hc2 := lemma1_const_r hx
  calc _ ≤ (1.29 * Real.logb 2 x + 5.8) * Real.log x * U := hmain
    _ ≤ 1.889 * Real.log x ^ 2 * U := mul_le_mul_of_nonneg_right hc2 hU0
    _ ≤ 1.889 * Real.log x ^ 2 * (Km * Real.sqrt C * Real.log x ^ 2 * x * D) :=
        mul_le_mul_of_nonneg_left hUle (by positivity)
    _ = Kblk_r KI KII * Real.sqrt C * Real.log x ^ 4 * x * D := by
        rw [Kblk_r, hKm]; ring

/-! ## All blocks: Theorem U*_top -/

/-- The decay of Theorem U*_top: `2^{-E}`, `E = min(½γ_I(0.35y-1), γ_II(2⌊y/80⌋)/20)`. -/
noncomputable def decayTop (γI γII : ℝ → ℝ) (y : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(min (γI (0.35 * y - 1) / 2) (γII (2 * (⌊y / 80⌋₊ : ℝ)) / 20)))

/-- **Theorem `thm:jtop-Utop` (Theorem U*_top)**, with the constant `2K' + 1 < 2442`.
Paper: D5, Section `sec:top`, Theorem `thm:jtop-Utop` (label `thm:jtop-Utop`), proof "All
blocks". -/
theorem thm_jtop_Utop_K {C : ℝ} (hC : 1 ≤ C) {x : ℝ} (hx : (2 : ℝ) ^ (400 : ℕ) ≤ x)
    {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hc : CarryConst C f) {γI γII : ℝ → ℝ}
    (hγI : Monotone γI) (hγII : Monotone γII) (hT1 : HypT1star γI f (Real.logb 2 x))
    (hT2 : HypT2star γII f (Real.logb 2 x)) (ϑ : ℝ) :
    ‖primeSum f x ϑ‖ ≤ (2 * Kblk_r 15 UstarTypeII.KII + 1) * Real.sqrt C * Real.log x ^ 4 * x *
      decayTop γI γII (Real.logb 2 x) := by
  set Kb := Kblk_r 15 UstarTypeII.KII with hKbdef
  have hKb : 3 ≤ Kb := by have := Kblk_r_ge 15 UstarTypeII.KII; linarith
  have hx1 : 1 ≤ x := le_trans (one_le_pow₀ (by norm_num)) hx
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  have hx2 : 2 ≤ x := le_trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num)
    (by norm_num : 1 ≤ 400))) hx
  have hL0 := log_nonneg_of_two_le hx2
  have hsC : 1 ≤ Real.sqrt C := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hC
  set ℓ := Real.logb 2 x with hℓ
  have hℓ400 : 400 ≤ ℓ := by
    rw [hℓ, Real.le_logb_iff_rpow_le (by norm_num) hx0]
    exact le_trans (le_of_eq (by norm_num)) hx
  clear hx
  set Dt := decayTop γI γII ℓ with hDt
  have hdec : 0 < Dt := by rw [hDt]; unfold decayTop; positivity
  have hG : ∀ u, ‖f u * ee (ϑ * u)‖ = 1 := fun u => by rw [norm_mul, hf, norm_ee, one_mul]
  have hps : ∀ y : ℝ, ∑ u ∈ Icc 1 ⌊y⌋₊, (Λ u : ℂ) * f u * ee (ϑ * u) =
      ∑ u ∈ Icc 1 ⌊y⌋₊, (Λ u : ℂ) * (f u * ee (ϑ * u)) := fun y =>
    sum_congr rfl (fun u _ => mul_assoc _ _ _)
  have hx3 : 3 ≤ x := by
    have h1 : x = (2 : ℝ) ^ ℓ := (Real.rpow_logb (by norm_num) (by norm_num) hx0).symm
    have h2 : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ ℓ :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    linarith
  set Kn := ⌊ℓ / 4⌋₊ with hKn
  have hKn1 : (Kn : ℝ) ≤ ℓ / 4 := Nat.floor_le (by linarith)
  have hKn2 : ℓ / 4 < Kn + 1 := Nat.lt_floor_add_one _
  set a : ℕ → ℕ := fun k => ⌊x / 2 ^ k⌋₊ with ha
  have ha_anti : ∀ i j, i ≤ j → a j ≤ a i := by
    intro i j hij
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_left hx0.le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) hij
  have ha0 : a 0 = ⌊x⌋₊ := by simp [ha]
  have hdecomp : primeSum f x ϑ =
      ∑ k ∈ range (Kn + 1), blockSum f (x / 2 ^ k) ϑ +
        ∑ u ∈ Icc 1 ⌊x / 2 ^ (Kn + 1)⌋₊, (Λ u : ℂ) * f u * ee (ϑ * u) := by
    unfold primeSum blockSum
    rw [← ha0, Icc_one_eq_Ioc_zero, Icc_one_eq_Ioc_zero,
      ← sum_Ioc_consecutive _ (Nat.zero_le (a (Kn + 1))) (ha_anti 0 (Kn + 1) (Nat.zero_le _)),
      sum_Ioc_telescope _ a ha_anti, add_comm]
    congr 1
    refine sum_congr rfl (fun k _ => ?_)
    simp only [ha]
    rw [div_div, ← pow_succ]
  rw [hdecomp]
  -- block bounds
  have hblk : ∀ k ∈ range (Kn + 1), ‖blockSum f (x / 2 ^ k) ϑ‖ ≤
      Kb * Real.sqrt C * Real.log x ^ 4 * Dt * (x * (1 / 2) ^ k) := by
    intro k hk
    have hk' : (k : ℝ) ≤ ℓ / 4 := by
      have : k ≤ Kn := Nat.lt_succ_iff.1 (mem_range.1 hk)
      exact (Nat.cast_le.2 this).trans hKn1
    have hxk := div_two_pow_eq hx0 k
    have hxk0 : 0 < x / 2 ^ k := by positivity
    have hlb : Real.logb 2 (x / 2 ^ k) = ℓ - k := by
      rw [hxk, Real.logb_rpow (by norm_num) (by norm_num)]
    have h300 : (2 : ℝ) ^ (300 : ℕ) ≤ x / 2 ^ k := by
      rw [hxk, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hT1k : HypT1blk γI f (Real.logb 2 (x / 2 ^ k)) := by
      intro κ lam h1 h2 h3 h4
      rw [hlb] at h2 h3 h4
      exact hT1 κ lam h1 (by linarith) (by linarith) (by linarith)
    have hT2k : HypT2star γII f (Real.logb 2 (x / 2 ^ k)) := by
      intro κ lam h1 h2
      rw [hlb] at h2
      exact hT2 κ lam h1 (by linarith)
    have hb := block_w hC hγI hγII hf hc h300 hT1k hT2k ϑ
    have hlogk : Real.log (x / 2 ^ k) ≤ Real.log x :=
      Real.log_le_log hxk0 (div_le_self hx0.le (one_le_pow₀ (by norm_num)))
    have hlogk0 : 0 ≤ Real.log (x / 2 ^ k) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ 2 ^ (300 : ℕ) := one_le_pow₀ (by norm_num)
      exact this.trans h300)
    have hdk : decayBlk γI γII (Real.logb 2 (x / 2 ^ k)) ≤ Dt := by
      rw [hlb, hDt]; unfold decayBlk decayTop
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      apply neg_le_neg
      apply min_le_min
      · have := hγI (show 0.35 * ℓ - 1 ≤ 0.47 * (ℓ - k) - 2 by linarith)
        linarith
      · have hfl : ⌊ℓ / 80⌋₊ ≤ ⌊(ℓ - k) / 60⌋₊ := by
          apply Nat.floor_mono; linarith
        have := hγII (show 2 * (⌊ℓ / 80⌋₊ : ℝ) ≤ 2 * (⌊(ℓ - k) / 60⌋₊ : ℝ) by
          have : (⌊ℓ / 80⌋₊ : ℝ) ≤ ⌊(ℓ - k) / 60⌋₊ := by exact_mod_cast hfl
          linarith)
        linarith
    have hd0 : 0 ≤ decayBlk γI γII (Real.logb 2 (x / 2 ^ k)) := by unfold decayBlk; positivity
    calc ‖blockSum f (x / 2 ^ k) ϑ‖
        ≤ Kb * Real.sqrt C * Real.log (x / 2 ^ k) ^ 4 * (x / 2 ^ k) *
            decayBlk γI γII (Real.logb 2 (x / 2 ^ k)) := hb
      _ ≤ Kb * Real.sqrt C * Real.log x ^ 4 * (x / 2 ^ k) * Dt := by
          have hKC : 0 ≤ Kb * Real.sqrt C := by positivity
          have h4 : Real.log (x / 2 ^ k) ^ 4 ≤ Real.log x ^ 4 := pow_le_pow_left₀ hlogk0 hlogk 4
          have e1 : Kb * Real.sqrt C * Real.log (x / 2 ^ k) ^ 4 ≤ Kb * Real.sqrt C * Real.log x ^ 4 :=
            mul_le_mul_of_nonneg_left h4 hKC
          have e2 := mul_le_mul_of_nonneg_right e1 hxk0.le
          exact mul_le_mul e2 hdk hd0 (by positivity)
      _ = Kb * Real.sqrt C * Real.log x ^ 4 * Dt * (x * (1 / 2) ^ k) := by
          rw [one_div, inv_pow]; ring
  have hblocks : ‖∑ k ∈ range (Kn + 1), blockSum f (x / 2 ^ k) ϑ‖ ≤
      2 * Kb * Real.sqrt C * Real.log x ^ 4 * x * Dt := by
    refine (norm_sum_le _ _).trans ((sum_le_sum hblk).trans ?_)
    rw [← mul_sum, ← mul_sum]
    have hs := sum_geometric_two_le (Kn + 1)
    have hP : 0 ≤ Kb * Real.sqrt C * Real.log x ^ 4 * Dt := by positivity
    calc Kb * Real.sqrt C * Real.log x ^ 4 * Dt * (x * ∑ i ∈ range (Kn + 1), (1 / 2 : ℝ) ^ i)
        ≤ Kb * Real.sqrt C * Real.log x ^ 4 * Dt * (x * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hx0.le) hP
      _ = 2 * Kb * Real.sqrt C * Real.log x ^ 4 * x * Dt := by ring
  -- tail
  have htail : ‖∑ u ∈ Icc 1 ⌊x / 2 ^ (Kn + 1)⌋₊, (Λ u : ℂ) * f u * ee (ϑ * u)‖ ≤
      Real.sqrt C * Real.log x ^ 4 * x * Dt := by
    set y := x / 2 ^ (Kn + 1) with hy
    have hy2 := div_two_pow_eq hx0 (Kn + 1)
    rw [← hy] at hy2
    have hy1 : 1 ≤ y := by
      rw [hy2]; apply Real.one_le_rpow (by norm_num); push_cast; linarith
    have hyx : y ≤ x := div_le_self hx0.le (one_le_pow₀ (by norm_num))
    rw [hps]
    refine (trivial_sum_le hy1 _ hG).trans ?_
    have hlogy : Real.log y ≤ Real.log x := Real.log_le_log (by linarith) hyx
    have hyd : y ≤ x * Dt := by
      have hfl : (⌊ℓ / 80⌋₊ : ℝ) ≤ ℓ / 80 := Nat.floor_le (by linarith)
      have hg : γII (2 * (⌊ℓ / 80⌋₊ : ℝ)) ≤ ⌊ℓ / 80⌋₊ := by
        have := gamma_le_half_pair hf (hT2 0 (2 * ⌊ℓ / 80⌋₊) (by omega) (by push_cast; linarith))
        push_cast at this; linarith
      have hE : min (γI (0.35 * ℓ - 1) / 2) (γII (2 * (⌊ℓ / 80⌋₊ : ℝ)) / 20) ≤ ℓ / 1600 :=
        (min_le_right _ _).trans (by linarith)
      have : x * Dt = (2 : ℝ) ^ (ℓ + -(min (γI (0.35 * ℓ - 1) / 2)
          (γII (2 * (⌊ℓ / 80⌋₊ : ℝ)) / 20))) := by
        rw [hDt]; unfold decayTop
        rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx0]
      rw [this, hy2]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast; linarith
    have hL1 : 1 ≤ Real.log x := by
      have : Real.exp 1 ≤ x := by
        have h3 : Real.exp 1 < 3 := by
          have := Real.exp_one_lt_d9; linarith
        linarith
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
    have hL4 : Real.log x ≤ Real.sqrt C * Real.log x ^ 4 := by
      have : Real.log x ≤ Real.log x ^ 4 := by
        calc Real.log x = Real.log x ^ 1 := (pow_one _).symm
          _ ≤ Real.log x ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
      exact this.trans (le_mul_of_one_le_left (by positivity) hsC)
    have hy0 : 0 ≤ y := by linarith
    calc y * Real.log y ≤ y * Real.log x := mul_le_mul_of_nonneg_left hlogy hy0
      _ ≤ (x * Dt) * (Real.sqrt C * Real.log x ^ 4) :=
          mul_le_mul hyd hL4 hL0 (by positivity)
      _ = Real.sqrt C * Real.log x ^ 4 * x * Dt := by ring
  calc ‖∑ k ∈ range (Kn + 1), blockSum f (x / 2 ^ k) ϑ +
        ∑ u ∈ Icc 1 ⌊x / 2 ^ (Kn + 1)⌋₊, (Λ u : ℂ) * f u * ee (ϑ * u)‖
      ≤ _ := norm_add_le _ _
    _ ≤ 2 * Kb * Real.sqrt C * Real.log x ^ 4 * x * Dt +
        Real.sqrt C * Real.log x ^ 4 * x * Dt := add_le_add hblocks htail
    _ = (2 * Kb + 1) * Real.sqrt C * Real.log x ^ 4 * x * Dt := by ring

/-- **Theorem `thm:jtop-Utop` (Theorem U*_top), as printed.** Paper: D5
(`papers/D5-prime-plus-integer/prime_plus_integer_every_n.tex`), Section `sec:top`, Theorem
`thm:jtop-Utop`. Let `C ≥ 1`, `x ≥ 2^{400}`, `y = log₂ x`, `f : ℕ → 𝕌` (unimodular) with the
carry property with constant `C`, `γ_I, γ_II : ℝ → ℝ` non-decreasing, and assume (T1*)
(`HypT1star γ_I f y`) and (T2*) (`HypT2star γ_II f y`). Then for every real `ϑ`,
`|Σ_{u≤x} Λ(u) f(u) e(ϑu)| ≤ 4000 C^{1/2} (log x)⁴ x 2^{-E}`,
`E = min(½γ_I(0.35y-1), γ_II(2⌊y/80⌋)/20)`. Fully covered (the constant obtained is
`2K' + 1 < 2442`); no published input is taken as a hypothesis: the proof of Theorem U* of MU26
is the project's Lean formalization (`UstarTypeI`, `UstarLemma11`, `UstarTypeIIa/b`,
`UstarTypeII`, `UstarBlock`), re-run here with (7) used only on the two windows. -/
theorem thm_jtop_Utop {C : ℝ} (hC : 1 ≤ C) {x : ℝ} (hx : (2 : ℝ) ^ (400 : ℕ) ≤ x)
    {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hc : CarryConst C f) {γI γII : ℝ → ℝ}
    (hγI : Monotone γI) (hγII : Monotone γII) (hT1 : HypT1star γI f (Real.logb 2 x))
    (hT2 : HypT2star γII f (Real.logb 2 x)) (ϑ : ℝ) :
    ‖primeSum f x ϑ‖ ≤ 4000 * Real.sqrt C * Real.log x ^ 4 * x *
      (2 : ℝ) ^ (-(min (γI (0.35 * Real.logb 2 x - 1) / 2)
        (γII (2 * (⌊Real.logb 2 x / 80⌋₊ : ℝ)) / 20))) := by
  have h := thm_jtop_Utop_K hC hx hf hc hγI hγII hT1 hT2 ϑ
  refine h.trans ?_
  have hKle : 2 * Kblk_r 15 UstarTypeII.KII + 1 ≤ 4000 := by
    have := Kr_lt; clear h hx hT1 hT2; linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hP : 0 ≤ Real.sqrt C * Real.log x ^ 4 * x *
      decayTop γI γII (Real.logb 2 x) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ x from le_trans (one_le_pow₀ (by norm_num)) hx)
    unfold decayTop; positivity
  have e : decayTop γI γII (Real.logb 2 x) = (2 : ℝ) ^ (-(min (γI (0.35 * Real.logb 2 x - 1) / 2)
        (γII (2 * (⌊Real.logb 2 x / 80⌋₊ : ℝ)) / 20))) := rfl
  rw [← e]
  calc (2 * Kblk_r 15 UstarTypeII.KII + 1) * Real.sqrt C * Real.log x ^ 4 * x *
        decayTop γI γII (Real.logb 2 x)
      = (2 * Kblk_r 15 UstarTypeII.KII + 1) * (Real.sqrt C * Real.log x ^ 4 * x *
        decayTop γI γII (Real.logb 2 x)) := by ring
    _ ≤ 4000 * (Real.sqrt C * Real.log x ^ 4 * x * decayTop γI γII (Real.logb 2 x)) :=
        mul_le_mul_of_nonneg_right hKle hP
    _ = _ := by ring

end DigitSums.D5JtopUtop

#print axioms DigitSums.D5JtopUtop.hFw_of_T2
#print axioms DigitSums.D5JtopUtop.cor65_w
#print axioms DigitSums.D5JtopUtop.typeII_L3w
#print axioms DigitSums.D5JtopUtop.block_w
#print axioms DigitSums.D5JtopUtop.thm_jtop_Utop_K
#print axioms DigitSums.D5JtopUtop.thm_jtop_Utop
