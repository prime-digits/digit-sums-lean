import DigitSums.UstarTools

/-!
# Theorem U* (MU26), package U2: W12 (gate G1), W4, W13

Source: `notes/goldbach-inventions-2026-11-24/paper3-uniform/note/sections/P5.tex`
(§`P5:inputs`, Proposition `P5:block`, §`P5:final`, the proof of Lemma `P5:L1`: the identity)
and `P1.tex` (Lemmas `P1:L4`, `P1:L5`, `P1:LE` (E3)). Only `q = 2`.

* W12: `HypHI`, `HypHII` (the type I / type II interfaces (H_I), (H_II) of §`P5:inputs`),
  `ThmUstarK`, `HypBlock` (Proposition `P5:block` as a Prop), and `ThmUstarK_of_block`: the
  final summation of §`P5:final` (small `x < 2^100` trivially, the dyadic blocks, the tail).
* W4: `L4_explicit`, `L5_one`, `L5_two`, `E3`.
* W13: `vaughan_identity` (a ring identity in `ArithmeticFunction ℝ`) and `vaughan_split`
  (`Σ_{x/2<n≤x} Λ(n) g(n) = S₁ - S₂ + S₃` with `S₁, S₂, S₃` the double/triple sums of the note).
* W14 (part): `exch_identity`, the exchange identity (`P5:exch`).

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.UstarPrimes

open Finset Real DigitSums DigitSums.UstarDefs DigitSums.UstarTools ArithmeticFunction

/-! ## W12. The interface statements and the final summation -/

/-- Theorem U* with the constant `K` in place of `4000`. -/
def ThmUstarK (K : ℝ) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ γ : ℝ → ℝ, Monotone γ → ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ = 1) → CarryConst C f →
    InF γ 10 f → ∀ x : ℝ, 2 ≤ x → ∀ ϑ : ℝ,
      ‖primeSum f x ϑ‖ ≤ K * Real.sqrt C * Real.log x ^ 4 * x * decay γ x

theorem ThmUstar_iff : ThmUstar ↔ ThmUstarK 4000 := Iff.rfl

theorem decay_pos (γ : ℝ → ℝ) (x : ℝ) : 0 < decay γ x := by unfold decay; positivity

theorem ThmUstarK_mono {K K' : ℝ} (hK : K ≤ K') (h : ThmUstarK K) : ThmUstarK K' := by
  intro C hC γ hγ f hf hc hF x hx ϑ
  refine (h C hC γ hγ f hf hc hF x hx ϑ).trans ?_
  have hP : 0 ≤ Real.sqrt C * Real.log x ^ 4 * x * decay γ x := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)
    have := decay_pos γ x
    have : (0 : ℝ) ≤ x := by linarith
    positivity
  calc K * Real.sqrt C * Real.log x ^ 4 * x * decay γ x
      = K * (Real.sqrt C * Real.log x ^ 4 * x * decay γ x) := by ring
    _ ≤ K' * (Real.sqrt C * Real.log x ^ 4 * x * decay γ x) := mul_le_mul_of_nonneg_right hK hP
    _ = K' * Real.sqrt C * Real.log x ^ 4 * x * decay γ x := by ring

theorem ThmUstar_of_ThmUstarK {K : ℝ} (hK : K ≤ 4000) (h : ThmUstarK K) : ThmUstar :=
  ThmUstarK_mono hK h

open Classical in
/-- **(H_I)**, the type I interface of MU26 §`P5:inputs` (Proposition 1* of Part P3, with the
range `0.3` and intervals `I_m` depending on `m`): for real `1 ≤ M ≤ N` with `M ≤ (MN)^{0.3}`,
`μ = Mexp M`, `ν = Mexp N` (`2^{μ-1} ≤ M < 2^μ`), every family of intervals `I_m ⊆ [0, MN]` and
every `ϑ`,
`Σ_{M/2<m≤M} |Σ_{n ≥ 1, mn ∈ I_m} f(mn) e(ϑ mn)| ≤ K_I C^{1/2} (μ+ν)² 2^{μ+ν-γ((μ+ν)/3)/2}`.
An interval of `ℝ` is an `OrdConnected` set (possibly empty or a point); `m, n` are positive
integers (`m ∈ dyad M`, and `n ∈ [1, MN]` is forced by `mn ∈ I_m ⊆ [0, MN]`). -/
def HypHI (KI : ℝ) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ γ : ℝ → ℝ, Monotone γ → ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ = 1) → CarryConst C f →
    InF γ 10 f → ∀ M N : ℝ, 1 ≤ M → M ≤ N → M ≤ (M * N) ^ (0.3 : ℝ) →
    ∀ I : ℕ → Set ℝ, (∀ m, (I m).OrdConnected) → (∀ m, I m ⊆ Set.Icc 0 (M * N)) → ∀ ϑ : ℝ,
      ∑ m ∈ dyad M, ‖∑ n ∈ (Icc 1 ⌊M * N⌋₊).filter (fun n => ((m * n : ℕ) : ℝ) ∈ I m),
          f (m * n) * ee (ϑ * ((m * n : ℕ) : ℝ))‖ ≤
        KI * Real.sqrt C * ((Mexp M + Mexp N : ℕ) : ℝ) ^ 2 *
          (2 : ℝ) ^ (((Mexp M + Mexp N : ℕ) : ℝ) - γ (((Mexp M + Mexp N : ℕ) : ℝ) / 3) / 2)

/-- **(H_II)**, the type II interface of MU26 §`P5:inputs` (Proposition 2* of Part P4): for
real `1 ≤ M ≤ N`, `μ = Mexp M`, `ν = Mexp N` with [MR15, (46)]
`(μ+ν)/4 ≤ μ ≤ ν ≤ 3(μ+ν)/4`, all `|a_m|, |b_n| ≤ 1` and every `ϑ`,
`|Σ_{M/2<m≤M} Σ_{N/2<n≤N} a_m b_n f(mn) e(ϑ mn)| ≤ K_II C^{1/2} (μ+ν)^{3/4} 2^{μ+ν-γ(2⌊μ/15⌋)/20}`. -/
def HypHII (KII : ℝ) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ γ : ℝ → ℝ, Monotone γ → ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ = 1) → CarryConst C f →
    InF γ 10 f → ∀ M N : ℝ, 1 ≤ M → M ≤ N →
    ((Mexp M + Mexp N : ℕ) : ℝ) / 4 ≤ (Mexp M : ℝ) → Mexp M ≤ Mexp N →
    (Mexp N : ℝ) ≤ 3 * ((Mexp M + Mexp N : ℕ) : ℝ) / 4 →
    ∀ a b : ℕ → ℂ, (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) → ∀ ϑ : ℝ,
      ‖∑ m ∈ dyad M, ∑ n ∈ dyad N, a m * b n * f (m * n) * ee (ϑ * ((m * n : ℕ) : ℝ))‖ ≤
        KII * Real.sqrt C * ((Mexp M + Mexp N : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
          (2 : ℝ) ^ (((Mexp M + Mexp N : ℕ) : ℝ) - γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) / 20)

/-- The dyadic block `Σ_{x/2<n≤x} Λ(n) f(n) e(ϑ n)`. -/
noncomputable def blockSum (f : ℕ → ℂ) (x ϑ : ℝ) : ℂ :=
  ∑ u ∈ Ioc ⌊x / 2⌋₊ ⌊x⌋₊, (Λ u : ℂ) * f u * ee (ϑ * u)

/-- `2^{-γ₀(x)/20}` with `γ₀(x) = γ(2⌊log₂ x / 60⌋)`. -/
noncomputable def decay0 (γ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(γ (2 * (⌊Real.logb 2 x / 60⌋₊ : ℝ)) / 20))

/-- **Proposition `P5:block`** (uniform block bound) as a Prop: for every `x ≥ 2^75`,
`|Σ_{x/2<n≤x} Λ(n) f(n) e(ϑn)| ≤ K_blk C^{1/2} (log x)^4 x 2^{-γ₀(x)/20}`. -/
def HypBlock (Kblk : ℝ) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ γ : ℝ → ℝ, Monotone γ → ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ = 1) → CarryConst C f →
    InF γ 10 f → ∀ x : ℝ, (2 : ℝ) ^ (75 : ℕ) ≤ x → ∀ ϑ : ℝ,
      ‖blockSum f x ϑ‖ ≤ Kblk * Real.sqrt C * Real.log x ^ 4 * x * decay0 γ x

/-- `K_blk = 2.02 max(6.6, 8.8 K_I, 65 K_II)` (Proposition `P5:block`). -/
noncomputable def Kblk (KI KII : ℝ) : ℝ := 2.02 * max 6.6 (max (8.8 * KI) (65 * KII))

/-- `K* = 2 K_blk + 1` (§`P5:final`, (`P5:Ustar`)). -/
noncomputable def Kstar (KI KII : ℝ) : ℝ := 2 * Kblk KI KII + 1

theorem Kblk_ge (KI KII : ℝ) : 13.332 ≤ Kblk KI KII := by
  unfold Kblk; have := le_max_left (6.6 : ℝ) (max (8.8 * KI) (65 * KII)); linarith

/-- The numerical closure (P6): with `K_I ≤ 18.4` (the type I constant, allowing for the
large sieve with `2Q²`) and `K_II ≤ 14.938`, `K* ≤ 4000` (in fact `K* < 3924`). -/
theorem Kstar_le_4000 {KI KII : ℝ} (hI : KI ≤ 18.4) (hII : KII ≤ 14.938) :
    Kstar KI KII ≤ 4000 := by
  unfold Kstar Kblk
  have h1 : max (8.8 * KI) (65 * KII) ≤ 970.97 := max_le (by linarith) (by linarith)
  have h2 : max (6.6 : ℝ) (max (8.8 * KI) (65 * KII)) ≤ 970.97 := max_le (by norm_num) h1
  linarith

/-! ### Auxiliary facts for the summation -/

theorem sum_Ioc_telescope (F : ℕ → ℂ) (a : ℕ → ℕ) (ha : ∀ i j, i ≤ j → a j ≤ a i) (n : ℕ) :
    ∑ u ∈ Ioc (a n) (a 0), F u = ∑ k ∈ range n, ∑ u ∈ Ioc (a (k + 1)) (a k), F u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih, ← sum_Ioc_consecutive F (ha n (n + 1) (Nat.le_succ n))
      (ha 0 n (Nat.zero_le n)), add_comm]

/-- `(H₀)` at `λ = 2m`: `γ(2m) ≤ m`. -/
theorem gamma_two_mul_le {γ : ℝ → ℝ} {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hF : InF γ 10 f)
    (m : ℕ) : γ (2 * (m : ℝ)) ≤ m := by
  have := gamma_le_half (by norm_num) hf hF (2 * m)
  push_cast at this
  linarith

theorem log_nonneg_of_two_le {x : ℝ} (hx : 2 ≤ x) : 0 ≤ Real.log x :=
  Real.log_nonneg (by linarith)

/-- Small `x`: `2 ≤ x < 2^100` gives `decay γ x ≥ 1/2` (from `γ(2) ≤ 1`). -/
theorem decay_ge_half {γ : ℝ → ℝ} (hγ : Monotone γ) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1)
    (hF : InF γ 10 f) {x : ℝ} (hx : 2 ≤ x) (hl : Real.logb 2 x < 100) :
    1 / 2 ≤ decay γ x := by
  unfold decay
  have hl0 : 0 ≤ Real.logb 2 x := Real.logb_nonneg one_lt_two (by linarith)
  have hfl : ⌊Real.logb 2 x / 80⌋₊ ≤ 1 := by
    have : ⌊Real.logb 2 x / 80⌋₊ < 2 := (Nat.floor_lt (by positivity)).2 (by push_cast; linarith)
    omega
  have hfl' : (⌊Real.logb 2 x / 80⌋₊ : ℝ) ≤ 1 := by exact_mod_cast hfl
  have hg : γ (2 * (⌊Real.logb 2 x / 80⌋₊ : ℝ)) ≤ 1 := by
    have h1 := hγ (show 2 * (⌊Real.logb 2 x / 80⌋₊ : ℝ) ≤ 2 * ((1 : ℕ) : ℝ) by push_cast; linarith)
    have h2 := gamma_two_mul_le hf hF 1
    norm_num at h1 h2
    linarith
  calc (1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- `x = 2^{log₂ x}` and `x / 2^k = 2^{log₂ x - k}`. -/
theorem div_two_pow_eq {x : ℝ} (hx : 0 < x) (k : ℕ) :
    x / 2 ^ k = (2 : ℝ) ^ (Real.logb 2 x - k) := by
  rw [Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx,
    Real.rpow_natCast]

/-- **The final summation of MU26 §`P5:final`** (proof of (`P5:Ustar`)), against the block
bound: if Proposition `P5:block` holds with the constant `K_blk ≥ 3`, then Theorem U* holds with
`K* = 2 K_blk + 1`. Covered: the trivial range `2 ≤ x < 2^100` (via `ψ(x) ≤ x log x` and
`γ(2) ≤ 1`), the dyadic blocks `x/2^k ≥ x^{3/4} ≥ 2^75` (`k ≤ K`, `2^K ≤ x^{1/4} < 2^{K+1}`, with
`γ₀(x/2^k) ≥ γ₁(x)`), and the tail `ψ(x^{3/4})` via `(H₀)` (repair M2′). `(H₀)` is not a
hypothesis: it is `gamma_le_half` (from `InF`). The note needs only `K* ≥ 3.11` in the small
range; here `K_blk ≥ 3` is assumed (the note's `K_blk ≥ 2.02 · 6.6`, see `Kblk_ge`). -/
theorem ThmUstarK_of_block {Kb : ℝ} (hKb : 3 ≤ Kb) (hB : HypBlock Kb) :
    ThmUstarK (2 * Kb + 1) := by
  intro C hC γ hγ f hf hc hF x hx ϑ
  have hx0 : 0 < x := by linarith
  have hL0 := log_nonneg_of_two_le hx
  have hsC : 1 ≤ Real.sqrt C := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hC
  have hdec := decay_pos γ x
  have hG : ∀ u, ‖f u * ee (ϑ * u)‖ = 1 := fun u => by rw [norm_mul, hf, norm_ee, one_mul]
  have hps : ∀ y : ℝ, ∑ u ∈ Icc 1 ⌊y⌋₊, (Λ u : ℂ) * f u * ee (ϑ * u) =
      ∑ u ∈ Icc 1 ⌊y⌋₊, (Λ u : ℂ) * (f u * ee (ϑ * u)) := fun y =>
    sum_congr rfl (fun u _ => mul_assoc _ _ _)
  rcases lt_or_ge (Real.logb 2 x) 100 with hsmall | hlarge
  · -- small x
    have htriv : ‖primeSum f x ϑ‖ ≤ x * Real.log x := by
      unfold primeSum; rw [hps]; exact trivial_sum_le (by linarith) _ hG
    have hd := decay_ge_half hγ hf hF hx hsmall
    clear hsmall
    have hlog2 : 0.6931 ≤ Real.log x :=
      (Real.log_two_gt_d9.le.trans' (by norm_num)).trans (Real.log_le_log (by norm_num) hx)
    have hL3 : 0.3329 ≤ Real.log x ^ 3 := by
      calc (0.3329 : ℝ) ≤ 0.6931 ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hlog2 3
    have hK : 1 ≤ (2 * Kb + 1) * Real.sqrt C * Real.log x ^ 3 * decay γ x := by
      have e1 : 7 ≤ (2 * Kb + 1) * Real.sqrt C := by nlinarith
      have e2 : 7 * 0.3329 ≤ (2 * Kb + 1) * Real.sqrt C * Real.log x ^ 3 := by nlinarith
      nlinarith
    calc ‖primeSum f x ϑ‖ ≤ x * Real.log x := htriv
      _ ≤ x * Real.log x * ((2 * Kb + 1) * Real.sqrt C * Real.log x ^ 3 * decay γ x) := by
          have : 0 ≤ x * Real.log x := by positivity
          nlinarith
      _ = (2 * Kb + 1) * Real.sqrt C * Real.log x ^ 4 * x * decay γ x := by ring
  · -- large x
    set ℓ := Real.logb 2 x with hℓ
    have hℓ100 : 100 ≤ ℓ := hlarge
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
    -- decomposition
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
        Kb * Real.sqrt C * Real.log x ^ 4 * decay γ x * (x * (1 / 2) ^ k) := by
      intro k hk
      have hk' : (k : ℝ) ≤ ℓ / 4 := by
        have : k ≤ Kn := Nat.lt_succ_iff.1 (mem_range.1 hk)
        exact (Nat.cast_le.2 this).trans hKn1
      have hxk := div_two_pow_eq hx0 k
      have hxk0 : 0 < x / 2 ^ k := by positivity
      have h75 : (2 : ℝ) ^ (75 : ℕ) ≤ x / 2 ^ k := by
        rw [hxk, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      have hb := hB C hC γ hγ f hf hc hF (x / 2 ^ k) h75 ϑ
      have hlogk : Real.log (x / 2 ^ k) ≤ Real.log x :=
        Real.log_le_log hxk0 (div_le_self hx0.le (one_le_pow₀ (by norm_num)))
      have hlogk0 : 0 ≤ Real.log (x / 2 ^ k) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ 2 ^ (75 : ℕ) := one_le_pow₀ (by norm_num)
        linarith)
      have hdk : decay0 γ (x / 2 ^ k) ≤ decay γ x := by
        unfold decay0 decay
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hlb : Real.logb 2 (x / 2 ^ k) = ℓ - k := by rw [hxk, Real.logb_rpow (by norm_num) (by norm_num)]
        have hfl : ⌊ℓ / 80⌋₊ ≤ ⌊Real.logb 2 (x / 2 ^ k) / 60⌋₊ := by
          apply Nat.floor_mono; rw [hlb]; linarith
        have := hγ (show 2 * (⌊ℓ / 80⌋₊ : ℝ) ≤ 2 * (⌊Real.logb 2 (x / 2 ^ k) / 60⌋₊ : ℝ) by
          have : (⌊ℓ / 80⌋₊ : ℝ) ≤ ⌊Real.logb 2 (x / 2 ^ k) / 60⌋₊ := by exact_mod_cast hfl
          linarith)
        linarith
      have hd0 : 0 ≤ decay0 γ (x / 2 ^ k) := by unfold decay0; positivity
      calc ‖blockSum f (x / 2 ^ k) ϑ‖
          ≤ Kb * Real.sqrt C * Real.log (x / 2 ^ k) ^ 4 * (x / 2 ^ k) * decay0 γ (x / 2 ^ k) := hb
        _ ≤ Kb * Real.sqrt C * Real.log x ^ 4 * (x / 2 ^ k) * decay γ x := by
            have hKC : 0 ≤ Kb * Real.sqrt C := by positivity
            have h4 : Real.log (x / 2 ^ k) ^ 4 ≤ Real.log x ^ 4 := pow_le_pow_left₀ hlogk0 hlogk 4
            have e1 : Kb * Real.sqrt C * Real.log (x / 2 ^ k) ^ 4 ≤ Kb * Real.sqrt C * Real.log x ^ 4 :=
              mul_le_mul_of_nonneg_left h4 hKC
            have e2 := mul_le_mul_of_nonneg_right e1 hxk0.le
            exact mul_le_mul e2 hdk hd0 (by positivity)
        _ = Kb * Real.sqrt C * Real.log x ^ 4 * decay γ x * (x * (1 / 2) ^ k) := by
            rw [one_div, inv_pow]; ring
    have hblocks : ‖∑ k ∈ range (Kn + 1), blockSum f (x / 2 ^ k) ϑ‖ ≤
        2 * Kb * Real.sqrt C * Real.log x ^ 4 * x * decay γ x := by
      refine (norm_sum_le _ _).trans ((sum_le_sum hblk).trans ?_)
      rw [← mul_sum, ← mul_sum]
      have hs := sum_geometric_two_le (Kn + 1)
      have hP : 0 ≤ Kb * Real.sqrt C * Real.log x ^ 4 * decay γ x := by positivity
      calc Kb * Real.sqrt C * Real.log x ^ 4 * decay γ x * (x * ∑ i ∈ range (Kn + 1), (1 / 2 : ℝ) ^ i)
          ≤ Kb * Real.sqrt C * Real.log x ^ 4 * decay γ x * (x * 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hx0.le) hP
        _ = 2 * Kb * Real.sqrt C * Real.log x ^ 4 * x * decay γ x := by ring
    -- tail
    have htail : ‖∑ u ∈ Icc 1 ⌊x / 2 ^ (Kn + 1)⌋₊, (Λ u : ℂ) * f u * ee (ϑ * u)‖ ≤
        Real.sqrt C * Real.log x ^ 4 * x * decay γ x := by
      set y := x / 2 ^ (Kn + 1) with hy
      have hy2 := div_two_pow_eq hx0 (Kn + 1)
      rw [← hy] at hy2
      have hy1 : 1 ≤ y := by
        rw [hy2]; apply Real.one_le_rpow (by norm_num); push_cast; linarith
      have hyx : y ≤ x := div_le_self hx0.le (one_le_pow₀ (by norm_num))
      rw [hps]
      refine (trivial_sum_le hy1 _ hG).trans ?_
      have hlogy : Real.log y ≤ Real.log x := Real.log_le_log (by linarith) hyx
      have hyd : y ≤ x * decay γ x := by
        have hg := gamma_two_mul_le hf hF ⌊ℓ / 80⌋₊
        have hfl : (⌊ℓ / 80⌋₊ : ℝ) ≤ ℓ / 80 := Nat.floor_le (by linarith)
        have : x * decay γ x = (2 : ℝ) ^ (ℓ + -(γ (2 * (⌊ℓ / 80⌋₊ : ℝ)) / 20)) := by
          unfold decay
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
        _ ≤ (x * decay γ x) * (Real.sqrt C * Real.log x ^ 4) :=
            mul_le_mul hyd hL4 hL0 (by positivity)
        _ = Real.sqrt C * Real.log x ^ 4 * x * decay γ x := by ring
    calc ‖∑ k ∈ range (Kn + 1), blockSum f (x / 2 ^ k) ϑ +
          ∑ u ∈ Icc 1 ⌊x / 2 ^ (Kn + 1)⌋₊, (Λ u : ℂ) * f u * ee (ϑ * u)‖
        ≤ _ := norm_add_le _ _
      _ ≤ 2 * Kb * Real.sqrt C * Real.log x ^ 4 * x * decay γ x +
          Real.sqrt C * Real.log x ^ 4 * x * decay γ x := add_le_add hblocks htail
      _ = (2 * Kb + 1) * Real.sqrt C * Real.log x ^ 4 * x * decay γ x := by ring

/-- Gate G1 in the shape `K* = 2 K_blk(K_I, K_II) + 1`: Proposition `P5:block` with
`K_blk = 2.02 max(6.6, 8.8 K_I, 65 K_II)` gives Theorem U* with `K* = Kstar K_I K_II`. -/
theorem ThmUstarK_of_block_Kblk {KI KII : ℝ} (hB : HypBlock (Kblk KI KII)) :
    ThmUstarK (Kstar KI KII) :=
  ThmUstarK_of_block (by have := Kblk_ge KI KII; linarith) hB

/-- What packages W14–W20 must deliver: (H_I) and (H_II) imply Proposition `P5:block`. -/
def BlockFromInterfaces (KI KII : ℝ) : Prop := HypHI KI → HypHII KII → HypBlock (Kblk KI KII)

/-- Gate G1, assembled: (block from interfaces) + (H_I) + (H_II) give Theorem U* with `K*`;
with `K_I ≤ 18.4`, `K_II ≤ 14.938` this is `ThmUstar` (`K = 4000`). -/
theorem ThmUstar_of_interfaces {KI KII : ℝ} (hBl : BlockFromInterfaces KI KII)
    (hI : HypHI KI) (hII : HypHII KII) (hKI : KI ≤ 18.4) (hKII : KII ≤ 14.938) : ThmUstar :=
  ThmUstar_of_ThmUstarK (Kstar_le_4000 hKI hKII) (ThmUstarK_of_block_Kblk (hBl hI hII))

/-! ## W4. Lemmas L4, L5 and (E3) of Part P1 -/

theorem abs_sin_pi_add_int (ξ : ℝ) (k : ℤ) : |Real.sin (π * (ξ + k))| = |Real.sin (π * ξ)| := by
  rw [show π * (ξ + k) = π * ξ + k * π by ring, Real.sin_add_int_mul_pi, abs_mul, abs_zpow,
    abs_neg, abs_one, one_zpow, one_mul]

theorem minSin_congr {U ξ η : ℝ} (h : |Real.sin (π * η)| = |Real.sin (π * ξ)|) :
    minSin U η = minSin U ξ := by
  unfold minSin
  have h0 : Real.sin (π * η) = 0 ↔ Real.sin (π * ξ) = 0 := by
    rw [← abs_eq_zero, h, abs_eq_zero]
  by_cases hs : Real.sin (π * ξ) = 0
  · simp only [hs, h0.2 hs, ↓reduceIte]
  · simp only [hs, mt h0.1 hs, ↓reduceIte, h]

theorem minSin_add_int (U ξ : ℝ) (k : ℤ) : minSin U (ξ + k) = minSin U ξ :=
  minSin_congr (abs_sin_pi_add_int ξ k)

theorem minSin_neg (U ξ : ℝ) : minSin U (-ξ) = minSin U ξ :=
  minSin_congr (by rw [mul_neg, Real.sin_neg, abs_neg])

theorem minSin_le_inv {U ξ : ℝ} (h : 0 < Real.sin (π * ξ)) : minSin U ξ ≤ (Real.sin (π * ξ))⁻¹ := by
  unfold minSin; simp only [h.ne', ↓reduceIte, abs_of_pos h]; exact min_le_right _ _

/-- `(log tan (y/2))' = 1 / sin y` on `(0, π)`. -/
theorem hasDerivAt_logtan {y : ℝ} (h0 : 0 < y) (h1 : y < π) :
    HasDerivAt (fun t => Real.log (Real.tan (t / 2))) (1 / Real.sin y) y := by
  have hc : 0 < Real.cos (y / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : 0 < Real.sin (y / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ht : 0 < Real.tan (y / 2) := by rw [Real.tan_eq_sin_div_cos]; positivity
  have hd0 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) y := by
    simpa using (hasDerivAt_id y).div_const 2
  have hd := (Real.hasDerivAt_tan hc.ne').comp y hd0
  refine (hd.log ht.ne').congr_deriv ?_
  simp only [Function.comp_apply]
  rw [Real.tan_eq_sin_div_cos, show y = 2 * (y / 2) by ring, Real.sin_two_mul]
  field_simp

/-- Midpoint convexity of `1/sin`: `2/sin y ≤ 1/sin(y+s) + 1/sin(y-s)`. -/
theorem inv_sin_midpoint {y s : ℝ} (hA : 0 < Real.sin (y + s)) (hB : 0 < Real.sin (y - s))
    (hS : 0 < Real.sin y) (hc : 0 ≤ Real.cos s) :
    2 / Real.sin y ≤ 1 / Real.sin (y + s) + 1 / Real.sin (y - s) := by
  rw [div_add_div _ _ hA.ne' hB.ne', div_le_div_iff₀ hS (mul_pos hA hB)]
  have e1 := Real.sin_sq_add_cos_sq y
  have e2 := Real.sin_sq_add_cos_sq s
  have hc1 : Real.cos s ≤ 1 := Real.cos_le_one s
  have key : (1 * Real.sin (y - s) + Real.sin (y + s) * 1) * Real.sin y -
      2 * (Real.sin (y + s) * Real.sin (y - s)) =
      2 * (1 - Real.cos s) * ((1 + Real.cos s) - Real.sin y ^ 2) := by
    rw [Real.sin_add, Real.sin_sub]
    linear_combination 2 * Real.sin s ^ 2 * e1 + 2 * (1 - Real.sin y ^ 2) * e2
  have hy2 : Real.sin y ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.cos y)]
  have : 0 ≤ 2 * (1 - Real.cos s) * ((1 + Real.cos s) - Real.sin y ^ 2) := by
    apply mul_nonneg (by linarith); linarith
  linarith

/-- The midpoint–integral step of the note's independent proof of (`P1:L4-explicit`), written
with the antiderivative `log tan(y/2)` of `1/sin y` instead of an integral:
`2h / sin y ≤ log tan((y+h)/2) - log tan((y-h)/2)` for `0 ≤ h`, `0 < y - h`, `y + h < π`. -/
theorem midpoint_logtan {y h : ℝ} (hh0 : 0 ≤ h) (hyh : 0 < y - h)
    (hyh' : y + h < π) :
    2 * h / Real.sin y ≤ Real.log (Real.tan ((y + h) / 2)) - Real.log (Real.tan ((y - h) / 2)) := by
  set φ : ℝ → ℝ := fun s => Real.log (Real.tan ((y + s) / 2)) - Real.log (Real.tan ((y - s) / 2)) -
    2 * s / Real.sin y with hφ
  have hSy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hder : ∀ s ∈ Set.Icc 0 h, HasDerivAt φ
      (1 / Real.sin (y + s) + 1 / Real.sin (y - s) - 2 / Real.sin y) s := by
    intro s hs
    obtain ⟨hs0, hs1⟩ := hs
    have d1 := (hasDerivAt_logtan (y := y + s) (by linarith) (by linarith)).comp_const_add y s
    have d2 := (hasDerivAt_logtan (y := y - s) (by linarith) (by linarith)).comp_const_sub y s
    have d3 : HasDerivAt (fun s => 2 * s / Real.sin y) (2 / Real.sin y) s := by
      simpa using ((hasDerivAt_id s).const_mul 2).div_const (Real.sin y)
    convert (d1.sub d2).sub d3 using 1
    ring
  have hmono : MonotoneOn φ (Set.Icc 0 h) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 h)
    · exact fun s hs => (hder s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hder s (Set.Ioo_subset_Icc_self hs)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨hs0, hs1⟩ := hs
      have hA : 0 < Real.sin (y + s) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hB : 0 < Real.sin (y - s) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hc : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      have := inv_sin_midpoint hA hB hSy hc
      linarith
  have := hmono ⟨le_refl 0, hh0⟩ ⟨hh0, le_refl h⟩ hh0
  simp only [hφ, add_zero, sub_zero, mul_zero, zero_div, sub_self] at this
  linarith

/-- The function `G(u) = log tan(πu/(2M))`. -/
noncomputable def Gtan (M u : ℝ) : ℝ := Real.log (Real.tan (π * u / (2 * M)))

theorem Gtan_mono {M u v : ℝ} (hM : 0 < M) (hu : 0 < u) (huv : u ≤ v) (hv : v < M) :
    Gtan M u ≤ Gtan M v := by
  unfold Gtan
  have hpi := Real.pi_pos
  have a1 : 0 < π * u / (2 * M) := by positivity
  have a2 : π * v / (2 * M) < π / 2 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have a3 : π * u / (2 * M) ≤ π * v / (2 * M) :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have ht : 0 < Real.tan (π * u / (2 * M)) := Real.tan_pos_of_pos_of_lt_pi_div_two a1 (by linarith)
  apply Real.log_le_log ht
  exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, a2⟩ a3

/-- One term of the middle range: `1/sin(πu/M) ≤ (M/π)(G(u+1/2) - G(u-1/2))` for
`1/2 < u`, `u + 1/2 < M`. -/
theorem inv_sin_le_Gtan {M u : ℝ} (hu : 1 / 2 < u) (huM : u + 1 / 2 < M) :
    (Real.sin (π * (u / M)))⁻¹ ≤ M / π * (Gtan M (u + 1 / 2) - Gtan M (u - 1 / 2)) := by
  have hpi := Real.pi_pos
  have hM : 0 < M := by linarith
  have key := midpoint_logtan (y := π * (u / M)) (h := π / (2 * M)) (by positivity)
    (by rw [show π * (u / M) - π / (2 * M) = π * (u - 1 / 2) / M by field_simp];
        apply div_pos (by nlinarith) hM)
    (by rw [show π * (u / M) + π / (2 * M) = π * ((u + 1 / 2) / M) by field_simp]
        have : (u + 1 / 2) / M < 1 := (div_lt_one hM).2 huM
        nlinarith)
  have e1 : (π * (u / M) + π / (2 * M)) / 2 = π * (u + 1 / 2) / (2 * M) := by field_simp
  have e2 : (π * (u / M) - π / (2 * M)) / 2 = π * (u - 1 / 2) / (2 * M) := by field_simp
  rw [e1, e2] at key
  unfold Gtan
  have hS : 0 < Real.sin (π * (u / M)) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by have : u / M < 1 := (div_lt_one hM).2 (by linarith); nlinarith)
  have e3 : 2 * (π / (2 * M)) / Real.sin (π * (u / M)) = π / M * (Real.sin (π * (u / M)))⁻¹ := by
    field_simp
  rw [e3] at key
  calc (Real.sin (π * (u / M)))⁻¹ = M / π * (π / M * (Real.sin (π * (u / M)))⁻¹) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)

/-- The end values: `G(M-1) - G(1/2) ≤ 2 log M` for `M ≥ 2`. -/
theorem Gtan_ends {M : ℝ} (hM : 2 ≤ M) : Gtan M (M - 1) - Gtan M (1 / 2) ≤ 2 * Real.log M := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hM0 : 0 < M := by linarith
  unfold Gtan
  have a1 : π * (M - 1) / (2 * M) = π / 2 - π / (2 * M) := by field_simp
  have a2 : π * (1 / 2) / (2 * M) = π / (4 * M) := by field_simp; ring
  rw [a1, a2, Real.tan_pi_div_two_sub, Real.log_inv]
  have b1 : 0 < π / (2 * M) := by positivity
  have b2 : π / (2 * M) < π / 2 := div_lt_div_of_pos_left hpi (by norm_num) (by linarith)
  have b3 : 0 < π / (4 * M) := by positivity
  have b4 : π / (4 * M) < π / 2 := div_lt_div_of_pos_left hpi (by norm_num) (by linarith)
  have t1 : Real.log (π / (2 * M)) ≤ Real.log (Real.tan (π / (2 * M))) :=
    Real.log_le_log b1 (Real.le_tan b1.le b2)
  have t2 : Real.log (π / (4 * M)) ≤ Real.log (Real.tan (π / (4 * M))) :=
    Real.log_le_log b3 (Real.le_tan b3.le b4)
  have t3 : Real.log (π / (2 * M)) + Real.log (π / (4 * M)) = Real.log (π ^ 2 / (8 * M ^ 2)) := by
    rw [← Real.log_mul b1.ne' b3.ne']; congr 1; field_simp; ring
  have t4 : -Real.log (π ^ 2 / (8 * M ^ 2)) ≤ 2 * Real.log M := by
    rw [← Real.log_inv, ← Real.log_rpow hM0, inv_div]
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ (by positivity), show M ^ (2 : ℝ) = M ^ 2 by norm_cast]
    have h9 : 9 < π ^ 2 := by nlinarith
    have hM2 : 0 < M ^ 2 := by positivity
    nlinarith [mul_lt_mul_of_pos_left h9 hM2]
  linarith

/-- The core of the independent proof of (`P1:L4-explicit`): for `m' ≥ 1` and `0 ≤ θ ≤ 1/2`,
`Σ_{j<m'} min(U, |sin(π(j+θ)/m')|⁻¹) ≤ U + m' + (2m'/π) log m'`. -/
theorem L4_core {m' : ℕ} (hm : 1 ≤ m') {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (U : ℝ) :
    ∑ j ∈ range m', minSin U ((j + θ) / m') ≤ U + m' + 2 * m' / π * Real.log m' := by
  have hpi := Real.pi_pos
  obtain ⟨k, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by omega⟩
  rcases k with _ | k
  · simp only [zero_add, range_one, sum_singleton, Nat.cast_one, Real.log_one, mul_zero, add_zero]
    have := minSin_le U ((((0 : ℕ) : ℝ) + θ) / 1); linarith
  set M : ℝ := ((k + 1 + 1 : ℕ) : ℝ) with hMdef
  have hM2 : 2 ≤ M := by simp only [hMdef]; push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hM0 : 0 < M := by linarith
  rw [sum_range_succ, sum_range_succ']
  -- first term
  have hfirst : minSin U ((((0 : ℕ) : ℝ) + θ) / M) ≤ U := minSin_le _ _
  -- last term
  have hlast : minSin U ((((k + 1 : ℕ) : ℝ) + θ) / M) ≤ M := by
    have e : π * ((((k + 1 : ℕ) : ℝ) + θ) / M) = π - π * ((1 - θ) / M) := by
      simp only [hMdef]; push_cast; field_simp; ring
    have hy0 : 0 < π * ((1 - θ) / M) := by
      apply mul_pos hpi (div_pos (by linarith) hM0)
    have hy1 : π * ((1 - θ) / M) ≤ π / 2 := by
      have : (1 - θ) / M ≤ 1 / 2 := by rw [div_le_iff₀ hM0]; linarith
      nlinarith
    have hS : 2 * (π * ((1 - θ) / M)) / π ≤ Real.sin (π * ((((k + 1 : ℕ) : ℝ) + θ) / M)) := by
      rw [e, Real.sin_pi_sub]; exact E5_jordan hy0.le hy1
    have hS' : 1 / M ≤ 2 * (π * ((1 - θ) / M)) / π := by
      rw [show 2 * (π * ((1 - θ) / M)) / π = 2 * (1 - θ) / M by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hM0.le
    have hpos : 0 < Real.sin (π * ((((k + 1 : ℕ) : ℝ) + θ) / M)) :=
      lt_of_lt_of_le (by positivity) (hS'.trans hS)
    refine (minSin_le_inv hpos).trans ?_
    rw [inv_le_comm₀ hpos hM0, ← one_div]
    exact hS'.trans hS
  -- middle terms
  have hmid : ∑ i ∈ range k, minSin U ((((i + 1 : ℕ) : ℝ) + θ) / M) ≤ 2 * M / π * Real.log M := by
    set T : ℕ → ℝ := fun i => Gtan M ((i : ℝ) + 1 / 2 + θ) with hT
    have hterm : ∀ i ∈ range k, minSin U ((((i + 1 : ℕ) : ℝ) + θ) / M) ≤ M / π * (T (i + 1) - T i) := by
      intro i hi
      have hik : (i : ℝ) + 1 ≤ k := by exact_mod_cast (mem_range.1 hi)
      have hu1 : 1 / 2 < ((i + 1 : ℕ) : ℝ) + θ := by push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      have hu2 : ((i + 1 : ℕ) : ℝ) + θ + 1 / 2 < M := by simp only [hMdef]; push_cast; linarith
      have hS : 0 < Real.sin (π * ((((i + 1 : ℕ) : ℝ) + θ) / M)) :=
        Real.sin_pos_of_pos_of_lt_pi (by apply mul_pos hpi; apply div_pos (by linarith) hM0)
          (by have : (((i + 1 : ℕ) : ℝ) + θ) / M < 1 := (div_lt_one hM0).2 (by linarith)
              nlinarith)
      refine (minSin_le_inv hS).trans ((inv_sin_le_Gtan hu1 hu2).trans_eq ?_)
      simp only [hT]; push_cast; ring_nf
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum, sum_range_sub]
    have hTk : T k - T 0 ≤ Gtan M (M - 1) - Gtan M (1 / 2) := by
      simp only [hT, Nat.cast_zero, zero_add]
      have h1 : Gtan M ((k : ℝ) + 1 / 2 + θ) ≤ Gtan M (M - 1) :=
        Gtan_mono hM0 (by positivity) (by simp only [hMdef]; push_cast; linarith)
          (by linarith)
      have h2 : Gtan M (1 / 2) ≤ Gtan M (1 / 2 + θ) :=
        Gtan_mono hM0 (by norm_num) (by linarith) (by linarith)
      linarith
    have := Gtan_ends hM2
    calc M / π * (T k - T 0) ≤ M / π * (2 * Real.log M) :=
          mul_le_mul_of_nonneg_left (hTk.trans this) (by positivity)
      _ = 2 * M / π * Real.log M := by ring
  linarith

/-- (`P1:L4-explicit`) core for `0 ≤ θ < 1` (reflection `j ↦ m' - 1 - j` when `θ > 1/2`). -/
theorem L4_frac {m' : ℕ} (hm : 1 ≤ m') {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (U : ℝ) :
    ∑ j ∈ range m', minSin U ((j + θ) / m') ≤ U + m' + 2 * m' / π * Real.log m' := by
  rcases le_or_gt θ (1 / 2) with h | h
  · exact L4_core hm hθ0 h U
  · have hm0 : (0 : ℝ) < m' := by exact_mod_cast hm
    rw [← sum_range_reflect]
    have : ∀ j ∈ range m', minSin U ((((m' - 1 - j : ℕ) : ℝ) + θ) / m') =
        minSin U ((j + (1 - θ)) / m') := by
      intro j hj
      have hj' : j < m' := mem_range.1 hj
      have e : (((m' - 1 - j : ℕ) : ℝ) + θ) / m' = -((j + (1 - θ)) / m') + ((1 : ℤ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hm]; push_cast; field_simp; ring
      rw [e, minSin_add_int, minSin_neg]
    rw [sum_congr rfl this]
    exact L4_core hm (by linarith) (by linarith) U

/-- (`P1:L4-explicit`) core for any real shift `β`. -/
theorem L4_shift {m' : ℕ} (hm : 1 ≤ m') (β U : ℝ) :
    ∑ j ∈ range m', minSin U ((j + β) / m') ≤ U + m' + 2 * m' / π * Real.log m' := by
  have hm0 : (0 : ℝ) < m' := by exact_mod_cast hm
  set H : ℤ → ℝ := fun i => minSin U ((i + Int.fract β) / m') with hH
  have hper : ∀ i : ℤ, H (i + m') = H i := by
    intro i
    simp only [hH]
    rw [show ((i + (m' : ℤ) : ℤ) + Int.fract β) / (m' : ℝ) = (i + Int.fract β) / m' + ((1 : ℤ) : ℝ) by
      push_cast; field_simp; ring, minSin_add_int]
  have hmap : Ico ⌊β⌋ (⌊β⌋ + m') = (range m').image (fun k : ℕ => ⌊β⌋ + (k : ℤ)) := by
    ext x; simp only [mem_Ico, mem_image, mem_range]
    constructor
    · intro hx; exact ⟨(x - ⌊β⌋).toNat, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; omega
  have e1 : ∑ j ∈ range m', minSin U ((j + β) / m') = ∑ n ∈ Ico ⌊β⌋ (⌊β⌋ + m'), H n := by
    rw [hmap, sum_image (fun a _ b _ h => by simpa using h)]
    refine sum_congr rfl (fun j _ => ?_)
    simp only [hH]
    congr 2
    push_cast
    rw [Int.fract]; ring
  rw [e1, sum_Ico_block_int hper]
  simp only [hH, Int.cast_natCast]
  exact L4_frac hm (Int.fract_nonneg β) (Int.fract_lt_one β) U

/-- Multiplication by a unit `c` modulo `m'` permutes the residues: for an `m'`-periodic `H`,
`Σ_{n<m'} H(cn) = Σ_{j<m'} H(j)` when `gcd(c, m') = 1`. -/
theorem sum_mul_perm {m' : ℕ} (hm : 1 ≤ m') {c : ℤ} (hc : Int.gcd c m' = 1) (H : ℤ → ℝ)
    (hH : ∀ i k : ℤ, H (i + k * m') = H i) :
    ∑ n ∈ range m', H (c * n) = ∑ j ∈ range m', H j := by
  have hm0 : (0 : ℤ) < m' := by exact_mod_cast hm
  set i : ℕ → ℕ := fun n => ((c * n) % (m' : ℤ)).toNat with hi
  have hcast : ∀ n, ((i n : ℕ) : ℤ) = (c * n) % m' := fun n =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hm0.ne')
  have e : ∀ n ∈ range m', H (c * n) = H (i n) := by
    intro n _
    rw [hcast, ← hH ((c * n) % m') ((c * n) / m')]
    congr 1
    have := Int.emod_add_ediv_mul (c * n) m'
    linarith
  rw [sum_congr rfl e]
  have hmaps : ∀ n ∈ range m', i n ∈ range m' := by
    intro n _
    simp only [mem_range]
    have h1 := Int.emod_lt_of_pos (c * n) hm0
    have h2 := hcast n
    omega
  have hinj : Set.InjOn i (range m' : Set ℕ) := by
    intro n hn n' hn' h
    simp only [coe_range, Set.mem_Iio] at hn hn'
    have h1 : (c * n) % m' = (c * n') % m' := by rw [← hcast, ← hcast, h]
    have h2 : (m' : ℤ) ∣ c * ((n' : ℤ) - n) := by
      have := Int.ModEq.dvd (show c * (n : ℤ) ≡ c * n' [ZMOD m'] from h1)
      rwa [mul_sub]
    have h3 : (m' : ℤ) ∣ ((n' : ℤ) - n) :=
      Int.dvd_of_dvd_mul_right_of_gcd_one h2 (by rw [Int.gcd_comm]; exact hc)
    obtain ⟨k, hk⟩ := h3
    have hn1 : (n : ℤ) < m' := by exact_mod_cast hn
    have hn2 : (n' : ℤ) < m' := by exact_mod_cast hn'
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · have : (m' : ℤ) * k ≤ -m' := by nlinarith
      omega
    · subst hk0; simp at hk; omega
    · have : (m' : ℤ) ≤ m' * k := by nlinarith
      omega
  apply sum_nbij i hmaps hinj
  · exact Finset.surjOn_of_injOn_of_card_le i hmaps hinj le_rfl
  · intro n _; rfl

/-- **Lemma `P1:L4`** ([MR15, Lemma 4] = [MR10, Lemme 6]), the explicit form
(`P1:L4-explicit`): for `a ∈ ℤ`, `m ≥ 1`, `d = gcd(a, m)` and any real `b`, `U`,
`Σ_{0≤n≤m-1} min(U, |sin π(an+b)/m|⁻¹) ≤ dU + m + (2m/π) log m ≤ dU + m(1 + log m)`.
Proved by the note's independent proof (reduction to `d Σ_{j<m'} F_θ(j)`, convexity of `1/sin`,
the antiderivative `(m'/π) log tan(πu/(2m'))`, `cot y ≤ 1/y`, `√8 < π`), not via [MR10, (26)].
Paper: MU26 Part P1, Lemma `P1:L4`, (`P1:L4-explicit`). Fully covered; the hypothesis `U > 0`
is not needed (`min(U, ∞) = U` is `minSin`'s convention at `sin = 0`). The form
(`P1:L4-MR10`) is not formalized (later parts use only (`P1:L4-explicit`)). -/
theorem L4_explicit (a : ℤ) {m : ℕ} (hm : 1 ≤ m) (b U : ℝ) :
    ∑ n ∈ range m, minSin U ((a * n + b) / m) ≤
        (Int.gcd a m : ℝ) * U + m + 2 * m / π * Real.log m ∧
      (Int.gcd a m : ℝ) * U + m + 2 * m / π * Real.log m ≤
        (Int.gcd a m : ℝ) * U + m * (1 + Real.log m) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg hmR
  refine ⟨?_, ?_⟩
  swap
  · have : 2 * (m : ℝ) / π * Real.log m ≤ m * Real.log m := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpi]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m) hlogm]
    linarith
  set d := Int.gcd a m with hd
  have hd0 : 0 < d := Int.gcd_pos_of_ne_zero_right a (by exact_mod_cast (by omega : m ≠ 0))
  have hdm : d ∣ m := by
    have := Int.gcd_dvd_right a (m : ℤ)
    exact_mod_cast this
  set m' := m / d with hm'
  have hmm' : m = m' * d := (Nat.div_mul_cancel hdm).symm
  have hm'1 : 1 ≤ m' := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · rw [h, zero_mul] at hmm'; omega
    · exact h
  set a' := a / (d : ℤ) with ha'
  have haa' : a = a' * d := (Int.ediv_mul_cancel (Int.gcd_dvd_left a (m : ℤ))).symm
  have hcop : Int.gcd a' m' = 1 := by
    have := Int.gcd_div_gcd_div_gcd (i := a) (j := (m : ℤ)) (by rw [← hd]; exact hd0)
    rw [← hd] at this
    rwa [show ((m' : ℕ) : ℤ) = (m : ℤ) / (d : ℤ) by rw [hm']; push_cast [Nat.cast_div hdm]; rfl]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hm'R : (1 : ℝ) ≤ m' := by exact_mod_cast hm'1
  set H : ℤ → ℝ := fun i => minSin U ((i + b / d) / m') with hH
  have hHper : ∀ i k : ℤ, H (i + k * m') = H i := by
    intro i k
    simp only [hH]
    rw [show (((i + k * (m' : ℤ) : ℤ) : ℝ) + b / d) / m' = (i + b / d) / m' + (k : ℝ) by
      push_cast; field_simp; ring, minSin_add_int]
  have hterm : ∀ n ∈ range m, minSin U ((a * n + b) / m) = H (a' * n) := by
    intro n _
    simp only [hH]
    congr 1
    rw [haa', hmm']
    push_cast
    field_simp
  rw [sum_congr rfl hterm]
  have hblocks : ∑ n ∈ range m, H (a' * n) = d * ∑ n ∈ range m', H (a' * n) := by
    have := sum_Ico_blocks_nat (F := fun n : ℕ => H (a' * n)) (p := m')
      (by intro n; rw [show a' * ((n + m' : ℕ) : ℤ) = a' * n + a' * m' by push_cast; ring,
        hHper]) 0 d
    rw [zero_add, Nat.Ico_zero_eq_range, ← hmm'] at this
    exact this
  rw [hblocks, sum_mul_perm hm'1 hcop H hHper]
  have hS := L4_shift hm'1 (b / d) U
  have hS' : ∑ j ∈ range m', H j ≤ U + m' + 2 * m' / π * Real.log m' := by
    simp only [hH, Int.cast_natCast]; exact hS
  have hlog' : Real.log m' ≤ Real.log m :=
    Real.log_le_log (by linarith) (by exact_mod_cast Nat.div_le_self m d)
  have hmR' : (m : ℝ) = m' * d := by exact_mod_cast hmm'
  calc (d : ℝ) * ∑ n ∈ range m', H n ≤ d * (U + m' + 2 * m' / π * Real.log m') :=
        mul_le_mul_of_nonneg_left hS' hdR.le
    _ = d * U + m + 2 * m / π * Real.log m' := by rw [hmR']; ring
    _ ≤ d * U + m + 2 * m / π * Real.log m := by
        have : 0 ≤ 2 * (m : ℝ) / π := by positivity
        nlinarith

/-- **(E3)** of Lemma `P1:LE`: for every integer `Q ≥ 1` and real `b`,
`Σ_{0≤h<Q} min(Q, |sin π(h+b)/Q|⁻¹) ≤ Q(2 + log Q)`, and `≤ 3LQ` for `Q = 2^L`, `L ≥ 1`.
Paper: MU26 Part P1, Lemma `P1:LE` (E3), (`P1:E3`). Fully covered (from `L4_explicit` with
`a = 1`, `d = 1`, `m = U = Q`, as in the note). -/
theorem E3 {Q : ℕ} (hQ : 1 ≤ Q) (b : ℝ) :
    ∑ h ∈ range Q, minSin Q ((h + b) / Q) ≤ Q * (2 + Real.log Q) ∧
      ∀ L : ℕ, 1 ≤ L → Q = 2 ^ L → (Q : ℝ) * (2 + Real.log Q) ≤ 3 * L * Q := by
  refine ⟨?_, ?_⟩
  · obtain ⟨h1, h2⟩ := L4_explicit 1 hQ b Q
    rw [Int.gcd_one_left] at h1 h2
    push_cast at h1 h2
    simp only [one_mul] at h1
    linarith
  · intro L hL hQL
    have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
    rw [hQL]; push_cast
    rw [Real.log_pow]
    have := Real.log_two_lt_d9
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have h2L : (0 : ℝ) < 2 ^ L := by positivity
    have : 2 + (L : ℝ) * Real.log 2 ≤ 3 * L := by nlinarith
    nlinarith

/-- **Lemma `P1:L5`**, (`P1:L5-one`) ([MR15, Lemma 5], explicit, `b` may depend on `a`): for
`m ≥ 1`, real `A ≥ 0` (the note: `A ≥ 1`) and any reals `b_a`,
`Σ_{1≤a≤A} Σ_{0≤n<m} min(U, |sin π(an+b_a)/m|⁻¹) ≤ A(τ(m)U + m(1 + log m))`, for `U ≥ 0`.
Paper: MU26 Part P1, Lemma `P1:L5`. Fully covered. -/
theorem L5_one {m : ℕ} (hm : 1 ≤ m) {A : ℝ} (hA : 0 ≤ A) {U : ℝ} (hU : 0 ≤ U) (b : ℤ → ℝ) :
    ∑ a ∈ Icc 1 ⌊A⌋₊, ∑ n ∈ range m, minSin U (((a : ℤ) * n + b a) / m) ≤
      A * (tau m * U + m * (1 + Real.log m)) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hc : 0 ≤ (m : ℝ) * (1 + Real.log m) := by
    have := Real.log_nonneg hmR; positivity
  have step : ∀ a ∈ Icc 1 ⌊A⌋₊, ∑ n ∈ range m, minSin U (((a : ℤ) * n + b a) / m) ≤
      (Nat.gcd a m : ℝ) * U + m * (1 + Real.log m) := by
    intro a _
    obtain ⟨h1, h2⟩ := L4_explicit (a : ℤ) hm (b a) U
    rw [Int.gcd_natCast_natCast] at h1 h2
    linarith
  refine (sum_le_sum step).trans ?_
  rw [sum_add_distrib, ← sum_mul, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hg := E6_gcd_sum hA hm
  have hfl : (⌊A⌋₊ : ℝ) ≤ A := Nat.floor_le hA
  have e1 : (∑ a ∈ Icc 1 ⌊A⌋₊, (Nat.gcd a m : ℝ)) * U ≤ A * tau m * U :=
    mul_le_mul_of_nonneg_right hg hU
  have e2 : (⌊A⌋₊ : ℝ) * (m * (1 + Real.log m)) ≤ A * (m * (1 + Real.log m)) :=
    mul_le_mul_of_nonneg_right hfl hc
  nlinarith

/-- **Lemma `P1:L5`**, (`P1:L5-two`): the sum over `1 ≤ |a| ≤ A` (written as the sum over
`1 ≤ a ≤ A` of the terms at `a` and `-a`, with `b_a`, `b_{-a}` arbitrary) is at most
`2A(τ(m)U + m(1 + log m))`. Paper: MU26 Part P1, Lemma `P1:L5`. Fully covered. -/
theorem L5_two {m : ℕ} (hm : 1 ≤ m) {A : ℝ} (hA : 0 ≤ A) {U : ℝ} (hU : 0 ≤ U) (b : ℤ → ℝ) :
    ∑ a ∈ Icc 1 ⌊A⌋₊, (∑ n ∈ range m, minSin U (((a : ℤ) * n + b a) / m) +
        ∑ n ∈ range m, minSin U (((-(a : ℤ)) * n + b (-(a : ℤ))) / m)) ≤
      2 * A * (tau m * U + m * (1 + Real.log m)) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hc : 0 ≤ (m : ℝ) * (1 + Real.log m) := by
    have := Real.log_nonneg hmR; positivity
  have step : ∀ a ∈ Icc 1 ⌊A⌋₊, (∑ n ∈ range m, minSin U (((a : ℤ) * n + b a) / m) +
      ∑ n ∈ range m, minSin U (((-(a : ℤ)) * n + b (-(a : ℤ))) / m)) ≤
      2 * ((Nat.gcd a m : ℝ) * U + m * (1 + Real.log m)) := by
    intro a _
    obtain ⟨h1, h2⟩ := L4_explicit (a : ℤ) hm (b a) U
    obtain ⟨h3, h4⟩ := L4_explicit (-(a : ℤ)) hm (b (-(a : ℤ))) U
    rw [Int.gcd_natCast_natCast] at h1 h2
    rw [Int.neg_gcd, Int.gcd_natCast_natCast] at h3 h4
    push_cast at h1 h3 ⊢
    linarith
  refine (sum_le_sum step).trans ?_
  rw [← mul_sum, sum_add_distrib, ← sum_mul, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul]
  have hg := E6_gcd_sum hA hm
  have hfl : (⌊A⌋₊ : ℝ) ≤ A := Nat.floor_le hA
  have e1 : (∑ a ∈ Icc 1 ⌊A⌋₊, (Nat.gcd a m : ℝ)) * U ≤ A * tau m * U :=
    mul_le_mul_of_nonneg_right hg hU
  have e2 : (⌊A⌋₊ : ℝ) * (m * (1 + Real.log m)) ≤ A * (m * (1 + Real.log m)) :=
    mul_le_mul_of_nonneg_right hfl hc
  nlinarith

/-! ## W13. Vaughan's identity and the extraction of `S₁ - S₂ + S₃` -/

section Vaughan

open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

/-- **Vaughan's identity** (MU26 Part P5, proof of Lemma `P5:L1`, "The identity";
[MR10, p. 1599], [IK, Prop. 13.4]) as a ring identity in the Dirichlet ring
`ArithmeticFunction ℝ`, for arbitrary `F`, `G`:
`Λ = F + log·G − ζ·F·G + ζ·(μ − G)·(Λ − F)`. (The note's Dirichlet-series form
`-ζ'/ζ = F − ζ'G − ζFG + ζ(1/ζ − G)(−ζ'/ζ − F)`: `-ζ'/ζ ↔ Λ`, `−ζ' ↔ log`, `1/ζ ↔ μ`.)
Only `μ * ζ = 1` and `Λ * ζ = log` are used. Fully covered. -/
theorem vaughan_identity (F G : ArithmeticFunction ℝ) :
    (Λ : ArithmeticFunction ℝ) = F + ArithmeticFunction.log * G - (ζ : ArithmeticFunction ℝ) * F * G +
      (ζ : ArithmeticFunction ℝ) * ((μ : ArithmeticFunction ℝ) - G) * (Λ - F) := by
  have h1 : ((μ : ArithmeticFunction ℝ) * ζ) = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  have h2 : (Λ : ArithmeticFunction ℝ) * ζ = ArithmeticFunction.log :=
    ArithmeticFunction.vonMangoldt_mul_zeta
  linear_combination (-(Λ - F)) * h1 + G * h2

/-- `F = Λ 1_{≤u}`. -/
noncomputable def Fcut (u : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if (n : ℝ) ≤ u then Λ n else 0, by simp⟩

/-- `G = μ 1_{≤u}`. -/
noncomputable def Gcut (u : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if (n : ℝ) ≤ u then (μ n : ℝ) else 0, by simp⟩

theorem Fcut_apply (u : ℝ) (n : ℕ) : Fcut u n = if (n : ℝ) ≤ u then Λ n else 0 := rfl
theorem Gcut_apply (u : ℝ) (n : ℕ) : Gcut u n = if (n : ℝ) ≤ u then (μ n : ℝ) else 0 := rfl

/-- The pairs `(m, n)` of positive integers with `x/2 < mn ≤ x`. -/
noncomputable def pairs (x : ℝ) : Finset (ℕ × ℕ) :=
  ((Icc 1 ⌊x⌋₊) ×ˢ (Icc 1 ⌊x⌋₊)).filter (fun p => p.1 * p.2 ∈ dyad x)

/-- The triples `(a, b, c)` of positive integers with `x/2 < abc ≤ x`. -/
noncomputable def triples (x : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  ((Icc 1 ⌊x⌋₊) ×ˢ (Icc 1 ⌊x⌋₊) ×ˢ (Icc 1 ⌊x⌋₊)).filter (fun t => t.1 * t.2.1 * t.2.2 ∈ dyad x)

theorem mem_dyad_bounds {x : ℝ} {N : ℕ} (h : N ∈ dyad x) : 1 ≤ N ∧ N ≤ ⌊x⌋₊ := by
  unfold dyad at h; rw [mem_Ioc] at h; omega

theorem le_of_mul_eq {a b N : ℕ} (h : a * b = N) (hN : 1 ≤ N) : 1 ≤ a ∧ 1 ≤ b ∧ a ≤ N ∧ b ≤ N := by
  have ha : 1 ≤ a := by rcases Nat.eq_zero_or_pos a with h0 | h0 <;> [simp [h0] at h; exact h0]; omega
  have hb : 1 ≤ b := by rcases Nat.eq_zero_or_pos b with h0 | h0 <;> [simp [h0] at h; exact h0]; omega
  exact ⟨ha, hb, h ▸ Nat.le_mul_of_pos_right a hb, h ▸ Nat.le_mul_of_pos_left b ha⟩

/-- `Σ_{x/2<N≤x} Σ_{ab = N} ψ(a, b) = Σ_{x/2 < ab ≤ x} ψ(a, b)`. -/
theorem sum_dyad_antidiag (x : ℝ) (ψ : ℕ × ℕ → ℂ) :
    ∑ N ∈ dyad x, ∑ p ∈ N.divisorsAntidiagonal, ψ p = ∑ p ∈ pairs x, ψ p := by
  symm
  have hmaps : ∀ p ∈ pairs x, p.1 * p.2 ∈ dyad x := fun p hp => (mem_filter.1 hp).2
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl (fun N hN => ?_)
  obtain ⟨hN1, hN2⟩ := mem_dyad_bounds hN
  refine sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [pairs, mem_filter, mem_product, mem_Icc, Nat.mem_divisorsAntidiagonal]
  constructor
  · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
  · rintro ⟨h, -⟩
    obtain ⟨a1, b1, a2, b2⟩ := le_of_mul_eq h hN1
    exact ⟨⟨⟨⟨a1, by omega⟩, ⟨b1, by omega⟩⟩, h ▸ hN⟩, h⟩

/-- `Σ_{(a,k) : x/2<ak≤x} Σ_{bc = k} φ(a, b, c) = Σ_{x/2 < abc ≤ x} φ(a, b, c)`. -/
theorem sum_pairs_antidiag (x : ℝ) (φ : ℕ × ℕ × ℕ → ℂ) :
    ∑ p ∈ pairs x, ∑ q ∈ p.2.divisorsAntidiagonal, φ (p.1, q) = ∑ t ∈ triples x, φ t := by
  symm
  have hmaps : ∀ t ∈ triples x, (t.1, t.2.1 * t.2.2) ∈ pairs x := by
    intro t ht
    simp only [triples, mem_filter, mem_product, mem_Icc] at ht
    obtain ⟨⟨h1, -, -⟩, h4⟩ := ht
    obtain ⟨hN1, hN2⟩ := mem_dyad_bounds h4
    obtain ⟨a1, b1, a2, b2⟩ := le_of_mul_eq (show t.1 * (t.2.1 * t.2.2) = t.1 * t.2.1 * t.2.2 by ring) hN1
    simp only [pairs, mem_filter, mem_product, mem_Icc]
    exact ⟨⟨h1, ⟨b1, by omega⟩⟩, by rw [← mul_assoc]; exact h4⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl (fun p hp => ?_)
  have hm : ∑ q ∈ p.2.divisorsAntidiagonal, φ (p.1, q) =
      ∑ t ∈ p.2.divisorsAntidiagonal.image (fun q => (p.1, q)), φ t := by
    rw [sum_image (fun q _ q' _ h => by simpa using h)]
  rw [hm]
  refine sum_congr ?_ (fun _ _ => rfl)
  simp only [pairs, mem_filter, mem_product, mem_Icc] at hp
  obtain ⟨⟨⟨hp1, hp2⟩, ⟨hp3, hp4⟩⟩, hp5⟩ := hp
  ext ⟨a, b, c⟩
  simp only [triples, mem_filter, mem_product, mem_Icc, mem_image, Nat.mem_divisorsAntidiagonal,
    Prod.ext_iff]
  constructor
  · rintro ⟨_, h1, h2⟩
    exact ⟨(b, c), ⟨h2, by omega⟩, h1.symm, rfl, rfl⟩
  · rintro ⟨⟨b', c'⟩, ⟨h1, -⟩, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    subst h2 h3 h4
    obtain ⟨b1, c1, b2, c2⟩ := le_of_mul_eq h1 hp3
    refine ⟨⟨⟨⟨hp1, hp2⟩, ⟨b1, by omega⟩, ⟨c1, by omega⟩⟩, ?_⟩, rfl, h1⟩
    rw [mul_assoc, h1]; exact hp5

theorem sum_dyad_mul (x : ℝ) (A B : ArithmeticFunction ℝ) (g : ℕ → ℂ) :
    ∑ N ∈ dyad x, ((A * B) N : ℂ) * g N =
      ∑ p ∈ pairs x, (A p.1 : ℂ) * (B p.2 : ℂ) * g (p.1 * p.2) := by
  rw [← sum_dyad_antidiag]
  refine sum_congr rfl (fun N _ => ?_)
  rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl (fun p hp => ?_)
  rw [(Nat.mem_divisorsAntidiagonal.1 hp).1]; push_cast; ring

theorem sum_dyad_mul3 (x : ℝ) (A B C : ArithmeticFunction ℝ) (g : ℕ → ℂ) :
    ∑ N ∈ dyad x, ((A * (B * C)) N : ℂ) * g N =
      ∑ t ∈ triples x, (A t.1 : ℂ) * (B t.2.1 : ℂ) * (C t.2.2 : ℂ) * g (t.1 * t.2.1 * t.2.2) := by
  rw [sum_dyad_mul, ← sum_pairs_antidiag]
  refine sum_congr rfl (fun p _ => ?_)
  rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, mul_sum, sum_mul]
  refine sum_congr rfl (fun q hq => ?_)
  rw [← (Nat.mem_divisorsAntidiagonal.1 hq).1]; push_cast; ring_nf

open Classical in
/-- `S₁ = Σ_{m ≤ u, x/2 < mn ≤ x} μ(m) log(n) g(mn)`. -/
noncomputable def S1 (g : ℕ → ℂ) (x u : ℝ) : ℂ :=
  ∑ p ∈ (pairs x).filter (fun p => (p.1 : ℝ) ≤ u),
    (μ p.1 : ℂ) * (Real.log p.2 : ℂ) * g (p.1 * p.2)

open Classical in
/-- `S₂ = Σ_{m₁ ≤ u, m₂ ≤ u, x/2 < m₁m₂n ≤ x} μ(m₁) Λ(m₂) g(m₁m₂n)`. -/
noncomputable def S2 (g : ℕ → ℂ) (x u : ℝ) : ℂ :=
  ∑ t ∈ (triples x).filter (fun t => (t.1 : ℝ) ≤ u ∧ (t.2.1 : ℝ) ≤ u),
    (μ t.1 : ℂ) * (Λ t.2.1 : ℂ) * g (t.1 * t.2.1 * t.2.2)

open Classical in
/-- `S₃ = Σ_{u < m, u < n₁, x/2 < mn₁n₂ ≤ x} μ(m) Λ(n₁) g(mn₁n₂)`. -/
noncomputable def S3 (g : ℕ → ℂ) (x u : ℝ) : ℂ :=
  ∑ t ∈ (triples x).filter (fun t => u < (t.1 : ℝ) ∧ u < (t.2.1 : ℝ)),
    (μ t.1 : ℂ) * (Λ t.2.1 : ℂ) * g (t.1 * t.2.1 * t.2.2)

/-- **The extraction** (MU26 Part P5, proof of Lemma `P5:L1`, "The identity"; [MR10, p. 1599]):
for any `g : ℕ → ℂ` and `1 ≤ u ≤ x/2` (the note has `1 ≤ u ≤ x^{1/2}`, `x ≥ 4`, hence
`u ≤ x/2`; only `u ≤ x/2` is used, so that `F` vanishes on `(x/2, x]`),
`Σ_{x/2<n≤x} Λ(n) g(n) = S₁ − S₂ + S₃` with `S₁, S₂, S₃` exactly the double/triple sums of the
note. Fully covered (the lower bound `1 ≤ u` is not needed). -/
theorem vaughan_split (g : ℕ → ℂ) {x u : ℝ} (hux : u ≤ x / 2) :
    ∑ n ∈ dyad x, (Λ n : ℂ) * g n = S1 g x u - S2 g x u + S3 g x u := by
  have hid : (Λ : ArithmeticFunction ℝ) = Fcut u + Gcut u * ArithmeticFunction.log -
      Gcut u * (Fcut u * (ζ : ArithmeticFunction ℝ)) +
      ((μ : ArithmeticFunction ℝ) - Gcut u) * ((Λ - Fcut u) * (ζ : ArithmeticFunction ℝ)) := by
    have := vaughan_identity (Fcut u) (Gcut u)
    linear_combination this
  have hcoef : ∀ n ∈ dyad x, (Λ n : ℂ) * g n =
      (((Gcut u * ArithmeticFunction.log) n : ℝ) : ℂ) * g n -
        (((Gcut u * (Fcut u * (ζ : ArithmeticFunction ℝ))) n : ℝ) : ℂ) * g n +
        ((((μ : ArithmeticFunction ℝ) - Gcut u) *
          ((Λ - Fcut u) * (ζ : ArithmeticFunction ℝ))) n : ℝ) * g n := by
    intro n hn
    have h := congrArg (fun A : ArithmeticFunction ℝ => A n) hid
    simp only [add_apply, sub_apply] at h
    have hx1 : 1 ≤ x := by
      have := mem_dyad_bounds hn
      exact (Nat.one_le_floor_iff x).1 (by omega)
    have hF : Fcut u n = 0 := by
      have := ((mem_dyad (by linarith) n).1 hn).1
      rw [Fcut_apply]; split_ifs with hnu
      · exfalso; linarith
      · rfl
    rw [hF, zero_add] at h
    rw [h]; push_cast; ring
  rw [sum_congr rfl hcoef, sum_add_distrib, sum_sub_distrib, sum_dyad_mul, sum_dyad_mul3,
    sum_dyad_mul3]
  have hz : ∀ t ∈ triples x, ((ζ : ArithmeticFunction ℝ) t.2.2) = 1 := by
    intro t ht
    simp only [triples, mem_filter, mem_product, mem_Icc] at ht
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
    simp [show t.2.2 ≠ 0 by omega]
  congr 1
  congr 1
  · unfold S1; rw [sum_filter]
    refine sum_congr rfl (fun p _ => ?_)
    rw [Gcut_apply, ArithmeticFunction.log_apply]
    split_ifs <;> push_cast <;> ring
  · unfold S2; rw [sum_filter]
    refine sum_congr rfl (fun t ht => ?_)
    rw [Gcut_apply, Fcut_apply, hz t ht]
    split_ifs <;> first | (exfalso; tauto) | (push_cast; ring1)
  · unfold S3; rw [sum_filter]
    refine sum_congr rfl (fun t ht => ?_)
    rw [sub_apply, sub_apply, ArithmeticFunction.intCoe_apply, Gcut_apply, Fcut_apply, hz t ht]
    simp only [← not_le]
    split_ifs <;> first | (exfalso; tauto) | (push_cast; ring1)

end Vaughan

/-! ## W14 (part). The exchange identity (`P5:exch`) -/

theorem dyad_pos {X : ℝ} (hX : 0 ≤ X) {m : ℕ} (hm : m ∈ dyad X) : (0 : ℝ) < m := by
  have := ((mem_dyad hX m).1 hm).1
  have : (0 : ℝ) ≤ X / 2 := by positivity
  linarith

open Classical in
/-- **The exchange identity** (`P5:exch`) of MU26 Part P5 (proof of Lemma `P5:L1`): for real
`x, M > 0` and complex `(α_m), (β_n)`, with `M⁽⁰⁾ = x/M`, `M⁽¹⁾ = 2x/M`,
`α'_m = α_m 1_{(M/2, M]}(m)`:
`Σ_{M/2<m≤M} α_m Σ_{x/(2m)<n≤x/m} β_n g(mn) = Σ_{j=0}^{1} Σ_{M⁽ʲ⁾/2<n≤M⁽ʲ⁾} β_n Σ_{x/(2n)<m≤x/n} α'_m g(mn)`.
Fully covered. -/
theorem exch_identity (g : ℕ → ℂ) {x M : ℝ} (hx : 0 < x) (hM : 0 < M) (α β : ℕ → ℂ) :
    ∑ m ∈ dyad M, α m * ∑ n ∈ dyad (x / m), β n * g (m * n) =
      ∑ n ∈ dyad (x / M), β n * ∑ m ∈ dyad (x / n), (if m ∈ dyad M then α m else 0) * g (m * n) +
      ∑ n ∈ dyad (2 * x / M), β n *
        ∑ m ∈ dyad (x / n), (if m ∈ dyad M then α m else 0) * g (m * n) := by
  have hdisj : Disjoint (dyad (x / M)) (dyad (2 * x / M)) := by
    unfold dyad
    rw [show 2 * x / M / 2 = x / M by ring]
    exact Ioc_disjoint_Ioc_of_le le_rfl
  rw [← sum_union hdisj]
  simp only [mul_sum]
  rw [sum_comm' (t' := dyad (x / M) ∪ dyad (2 * x / M))
    (s' := fun n => (dyad (x / n)).filter (fun m => m ∈ dyad M))]
  · refine sum_congr rfl (fun n _ => ?_)
    rw [sum_filter]
    refine sum_congr rfl (fun m _ => ?_)
    split_ifs <;> ring
  · intro m n
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hm, hn⟩
      have hm0 := dyad_pos hM.le hm
      have hn0 := dyad_pos (by positivity) hn
      rw [mem_dyad hM.le] at hm
      rw [mem_dyad (by positivity)] at hn
      obtain ⟨hm1, hm2⟩ := hm
      obtain ⟨hn1, hn2⟩ := hn
      rw [div_div, div_lt_iff₀ (by positivity)] at hn1
      rw [le_div_iff₀ hm0] at hn2
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [mem_dyad (by positivity), div_div, div_lt_iff₀ (by positivity), le_div_iff₀ hn0]
        constructor <;> nlinarith
      · rw [mem_dyad hM.le]; exact ⟨hm1, hm2⟩
      · rcases le_or_gt (n : ℝ) (x / M) with h | h
        · left
          rw [mem_dyad (by positivity), div_div, div_lt_iff₀ (by positivity)]
          refine ⟨?_, h⟩
          nlinarith
        · right
          rw [mem_dyad (by positivity), show 2 * x / M / 2 = x / M by ring]
          refine ⟨h, ?_⟩
          rw [le_div_iff₀ hM]
          nlinarith
    · rintro ⟨⟨hm, hmM⟩, -⟩
      have hm0 := dyad_pos hM.le hmM
      refine ⟨hmM, ?_⟩
      have hn0 : (0 : ℝ) < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; simp [dyad] at hm
        · exact_mod_cast h
      rw [mem_dyad (by positivity)] at hm ⊢
      obtain ⟨h1, h2⟩ := hm
      rw [div_div, div_lt_iff₀ (by positivity)] at h1 ⊢
      rw [le_div_iff₀ hn0] at h2
      rw [le_div_iff₀ hm0]
      constructor <;> nlinarith

end DigitSums.UstarPrimes

#print axioms DigitSums.UstarPrimes.ThmUstarK_mono
#print axioms DigitSums.UstarPrimes.Kstar_le_4000
#print axioms DigitSums.UstarPrimes.ThmUstarK_of_block
#print axioms DigitSums.UstarPrimes.ThmUstarK_of_block_Kblk
#print axioms DigitSums.UstarPrimes.ThmUstar_of_interfaces
#print axioms DigitSums.UstarPrimes.L4_explicit
#print axioms DigitSums.UstarPrimes.E3
#print axioms DigitSums.UstarPrimes.L5_one
#print axioms DigitSums.UstarPrimes.L5_two
#print axioms DigitSums.UstarPrimes.vaughan_identity
#print axioms DigitSums.UstarPrimes.vaughan_split
#print axioms DigitSums.UstarPrimes.exch_identity
